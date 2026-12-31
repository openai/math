module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Ripple
public import OAI.NumberTheory.Langlands.LatticeModifications.Sunset.Tables.Diopter
import OAI.NumberTheory.Langlands.Sounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Spin

/-!
Price stages at a fixed angle.

We use a Twilight (Sunset) geometry `l` (at this level any sunset `s`)
to evaluate prices in chambers and at walls.
Chamber and wall poses have a uniform shape `(f,r)` of a pair of folds;
in a chamber `r=f`. `X` are colors on a face `c` (only values on `c`
matter here). These are here *before* folding; to be used once any
ultralimits have settled.

The actual stages are those of P4 Crown, at the induced angle of
`(f,r,X)`. We record eligibility conditions on that label and consequences,
and the behavior under enlarging the palette.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Wall

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}

open Supply FieldSetup Scope.Quake Sunset.Tables

namespace Paygrade

section
variable (l) (f r : Fold g.d.Leg)

/-- The `q`-geometry always has neutral words, by the shape of the lists. -/
lemma sound : (g.ripple l f r).SoundWave :=
  g.shape_neutral l f r

lemma ordinary : (g.ripple l f f).shape.Ordinary :=
  rfl

/-- Use the folded colors locally at the bank terrain. -/
abbrev site (X : Col → g.clock.Color) :=
  g.bank l f r (g.tags p f.turn) X

abbrev compass (X : Col → g.clock.Color) (c : Face) :=
  (g.ripple l f r).wheelDial (sound l f r) c (site l f r X).sched
end

section
variable {s : Sunset l} (b : s.Tables)

/-- Chamber price stage for a pose `f` and colors `X`. -/
abbrev leeward (f : Fold g.d.Leg) (X : Col → g.clock.Color) (c : Face) :=
  b.sunlit _ (sound l f f) c (site l f f X).sched

/-- Wall price stage for a mixed pose `(f,r)`. -/
abbrev windward (f r : Fold g.d.Leg) (X : Col → g.clock.Color) (c : Face) :=
  b.halo _ (sound l f r) c (site l f r X).sched
end

/-- Eligibility conditions at a palette of colors. -/
structure Eligible (s : Sunset l) (f r : Fold g.d.Leg) (X : Col → g.clock.Color)
    (c : Face) : Prop where
  fits : (site l f r X).Fits c
  nonempty : c.Nonempty
  sunset : s.Fits (g.ripple l f r)
  divided : (g.ripple l f r).Divided
  brackets : (g.ripple l f r).Brackets c ((site l f r X).sched.paint c)
  visits : ∀ a ∈ c, g.clock.Chamber p f (X a) ∨ g.clock.Chamber p r (X a)
  solo : f = r → (compass l f r X c).Valid

variable {f r : Fold g.d.Leg} {X Y : Col → g.clock.Color} {c d : Face}
variable {s : Sunset l} {b : s.Tables} {R : Legend.Patch l}

lemma side_eq (l : g.setup.Scope p) (f r : Fold g.d.Leg) {a}
    (e : X a = Y a) :
    (site l f r X).side a = (site l f r Y).side a :=
  congrArg (g.bankSide p f r) e

lemma colors_eq (l : g.setup.Scope p) (f r : Fold g.d.Leg) {a}
    (e : X a = Y a) :
    (site l f r X).colors a = (site l f r Y).colors a :=
  congrArg (g.clock.fold p f) e

namespace Eligible

lemma valid (h : Eligible s f f X c) : (compass l f f X c).Valid :=
  h.solo rfl

lemma chamber (h : Eligible s f f X c) (a : Col) (ha : a ∈ c) :
    g.clock.Chamber p f (X a) :=
  or_self_iff.mp (h.visits a ha)

lemma worthy (h : Eligible s f r X c) (rd : b.Ready R) :
    (b.table _ (sound l f r)).Worthy R :=
  rd.worthy _ _ h.sunset h.divided

variable {j : ℕ}

lemma active_pair (h : Eligible s f r X c) (rd : b.Ready R) (hs : c.slots = {j}) :
    (windward b f r X c).Active R (site l f r X) j :=
  (h.worthy rd).active hs h.fits.legal rfl

lemma active (h : Eligible s f f X c) (rd : b.Ready R) (hs : c.slots = {j}) :
    (leeward b f X c).Active R (site l f f X) j :=
  (h.worthy rd).active_plain (ordinary _ _) hs h.fits.legal rfl

lemma restricts (h : Eligible s f r X c) (rd : b.Ready R)
    (cd : c ⊆ d) (e : ∀ i ∈ c, X i = Y i) :
    (windward b f r X c).book.Restricts (windward b f r Y d).book (c.extendTo d) :=
  (h.worthy rd).restricts _ _ h.nonempty h.brackets cd fun i hi =>
    ⟨side_eq l f r (e i hi), colors_eq l f r (e i hi)⟩

end Eligible

lemma compass_includes (l : g.setup.Scope p) (f r : Fold g.d.Leg)
    (cd : c ⊆ d) (e : ∀ i ∈ c, X i = Y i) :
    (compass l f r X c).Includes (compass l f r Y d) (c.extendTo d) :=
  Scope.Quake.includes _ _ _ cd fun i hi => colors_eq l f r (e i hi)

lemma still (l : g.setup.Scope p) (f r : Fold g.d.Leg)
    (e : ∀ i ∈ c, X i = Y i) (n) :
    Jog.still.Runs c (site l f r X) (site l f r Y) n :=
  ⟨rfl, fun a ha _ => ⟨side_eq _ _ _ (e a ha), colors_eq _ _ _ (e a ha)⟩⟩

/-- The witnesses for `f.Rotate r`. -/
structure Quarter {Leg : Type} (f r : Fold Leg) (m : List Leg) (i : Leg) : Prop where
  left : f.order = m ++ [i]
  right : r.order = i :: m
  here : r.turn i = f.turn i + 1
  there : ∀ j, j ≠ i → r.turn j = f.turn j

namespace Quarter

variable {i : g.d.Leg} {m : List g.d.Leg} (l : g.setup.Scope p)

lemma ripple (a : Quarter f r m i) :
    Rotate i (g.ripple l f f) false (g.ripple l r r) false :=
  g.ripple_rotate l a.left a.right a.here a.there

lemma shift (a : Quarter f r m i) (e : ∀ j ∈ c, X j = Y j) :
    ∀ j ∈ c, Jog.shift p i ((site l f f X).colors j) ((site l r r Y).colors j) := by
  intro j hj
  rw [← colors_eq _ _ _ (e j hj)]
  exact ((g.runs_cw l X c a.left a.right a.here a.there j.1).color j hj rfl).2.2

lemma runs (a : Quarter f r m i) (e : ∀ j ∈ c, X j = Y j) (n) :
    (Jog.ccw false false i).Runs c (site l r r Y) (site l f f X) n where
  links := ⟨rfl, rfl, a.ripple l⟩
  color j hj _ := ⟨g.bankSide_self .., g.bankSide_self .., a.shift l e j hj⟩

end Quarter

lemma Eligible.cross (w : f.Wall r) (σ : Bool)
    (h : Eligible s (cond σ r f) (cond σ r f) X c)
    (e : ∀ i ∈ c, X i = Y i) (n) :
    (Jog.cross false σ).Runs c
      (site l (cond σ r f) (cond σ r f) X) (site l f r Y) n := by
  have k := g.runs_cross l X c w σ h.chamber n
  refine ⟨k.links, fun a ha hn => ?_⟩
  rw [← side_eq _ _ _ (e a ha), ← colors_eq _ _ _ (e a ha)]
  exact k.color a ha hn

lemma Eligible.bank (w : f.Wall r) (σ : Bool)
    (h : Eligible s (cond σ r f) (cond σ r f) X c)
    (cd : c ⊆ d) (e : ∀ i ∈ c, X i = Y i) :
    Bank c (site l (cond σ r f) (cond σ r f) X).sched d (site l f r Y).sched σ where
  subset := cd
  side i hi := ((h.cross w σ e i.1).color i hi rfl).2.1
  color i hi := ((h.cross w σ e i.1).color i hi rfl).2.2

lemma bank_eq (l : g.setup.Scope p) (w : f.Wall r) (σ : Bool) :
    (g.ripple l f r).bank σ = g.ripple l (cond σ r f) (cond σ r f) :=
  (g.ripple_same l w σ).bank_eq rfl

end Paygrade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
