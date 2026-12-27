module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Hue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Wire.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Pages.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Main
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.API


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory _root_.CategoryTheory.Limits CategoryTheory.Limits

open BSD.Common BSD.SharedCat Replay Cascade Layers BSDSpec.Laurent.Layers Unwire

universe u
variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} {r : Ref K}
  {J : Type u} [Category.{0} J]
  {D : Type 1} [LargeCategory D] [Abelian D]
  {W : Modules ℤ ⥤ D} [W.Additive]
  {R : Type} [CommRing R]

variable {pg : Side (eRes S r) D}

/-- Studio: a stage available and lengths calibrated. -/
structure Studio (t : Almanac S r) (e : Route (art S r W) pg)
    (d : ℤ) (len : D → ℝ) (fin : D → Prop) where
  stage : Stage t (eRack S r) e d
  supply : t.Supply
  measures : Measures W len fin


section
open Raw
variable {C : P4.Context} {A : Atlas K S} {B : Sheet C} {I : Finset ℝ}
  (two : Provision.HasTwo S)
  (d : ℤ) (hd : d = 2 ∨ d = 3) (hle : d ≤ I.card)

private lemma maximal {X Y : CochainComplex D ℤ} (f : X ⟶ Y)
    (e : IsIso (HomologicalComplex.homologyMap f 3)) :
    imageSubobject (HomologicalComplex.homologyMap f 3) = ⊤ :=
  Subobject.image_eq_top_iff.mpr inferInstance

/-- In ≥4 axes the d=3 compact crop retains ⊤. -/
lemma actual_top (h : A.Comparison B I) (hI : 4 ≤ I.card) (x : EFin K S ℤ) :
    (Pages.Real.eval A B I).centerImage 3 x = ⊤ :=
  maximal _ ((h.compact_eval (Pages.finiteRep x) x.adm).iso 3 (by omega))

lemma formal_top (h : A.FComparison B I) (hI : 4 ≤ I.card) (x : EFin K S ℤ) :
    (Pages.Formal.eval A B I).centerImage 3 x = ⊤ :=
  maximal _ ((h.compact_eval (Pages.finiteRep x) x.adm).iso 3 (by omega))

include hd hle

theorem actualStudio (h : A.Comparison B I) :
    Nonempty (Studio (tableau two A.ref) (Pages.Real.eval A B I) d B.nlen FinLen) := by
  obtain ⟨s⟩ := (Pages.Real.focus A B I h d (by omega) hle).stage two hd
  exact ⟨⟨s, (tableau_claims two A.ref).supply, B.measures⟩⟩

open scoped Formal.Lengths

theorem formalStudio (h : A.FComparison B I) :
    Nonempty (Studio (tableau two A.ref) (Pages.Formal.eval A B I) d B.nlenF FinLen) := by
  obtain ⟨s⟩ := (Pages.Formal.focus A B I h d (by omega) hle).stage two hd
  exact ⟨⟨s, (tableau_claims two A.ref).supply, B.measuresF⟩⟩

end

structure Ticket (t : Almanac S r) (d : ℤ) (a : Tag J K S)
    (x : J ⥤ FiniteBd K S R) where
  levels : Queue J K S
  style : Style
  keeps : Keeps t d levels x
  ok : Allowed t style a x

namespace Studio

variable {t : Almanac S r} {e : Route (art S r W) pg}
  {d : ℤ} {len : D → ℝ} {fin : D → Prop}
  (s : Studio t e d len fin)
  {a : Tag J K S} {x : J ⥤ FiniteBd K S R}

include s

variable (a x) in
lemma ticket [FinitePast J] : Nonempty (Ticket t d a x) := by
  obtain ⟨c, k, -⟩ := calendar t s.supply x
  exact ⟨⟨_, .spin, k d, by intro h; cases h⟩⟩

def net (tick : Ticket t d a x) := capture s.stage a tick.levels tick.style x

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]

lemma pins (tick : Ticket t d a x) :
    Pins W (s.net tick) (feed (small R r a) x) :=
  receive a s.stage s.supply _ x _ tick.keeps tick.ok

/-! ### Localization, via the Replay interface -/

variable {X : Inputs K S R J} {lo hi : J → ℤ} {b : Bound X lo hi} {hx : SmallInput X}

theorem finite (tick : Ticket t d (listenAll K S J) (finiteList b hx)) :
    Pins W (s.net tick) (localizationDiagram r b none) :=
  finite_loc b s.stage s.supply _ _ _ tick.keeps tick.ok

end Studio

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  {X Y : Chain J R} {T : Net J R D}

private lemma push_square
    {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E] [Linear R C]
    (G : C ⥤ E) [G.Additive] {A B} (f : A ⟶ B) (k : R) :
    (pushEnd G A).comp (algebraMap R (End A)) k ≫ G.map f =
      G.map f ≫ (pushEnd G B).comp (algebraMap R (End B)) k := by
  change G.map (k • 𝟙 A) ≫ _ = _ ≫ G.map (k • 𝟙 B)
  rw [← G.map_comp, ← G.map_comp, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp, Category.comp_id]

private lemma records (h : DQRel X Y) : Xi (record W X) (record W Y) := by
  have : PreservesFiniteLimits (unscalar R) :=
    (inferInstance : PreservesFiniteLimits (forgetAb R))
  have : PreservesFiniteColimits (unscalar R) :=
    (inferInstance : PreservesFiniteColimits (forgetAb R))
  let F := (unscalar R ⋙ W).mapHomologicalComplex (ComplexShape.up ℤ)
  let G := (Functor.whiskeringRight J _ _).obj F
  induction h with
  | step f hf =>
    refine .rel _ _ ⟨G.map f, fun j => ?_, fun k => ?_⟩
    · exact (inferInstance : QuasiIso (F.map (f.app j)))
    · exact push_square G f k
  | symm _ ih => exact .symm _ _ ih
  | trans _ _ ih ih' => exact .trans _ _ _ ih ih'

lemma Pins.of_dq (p : Pins W T X) (h : DQRel X Y) : Pins W T Y where
  relates := .trans _ _ _ (records h.symm) p.relates
  finite j i := by
    have := p.finite j i
    exact Finite.of_equiv _ (h.homologyApp i j).toLinearEquiv.toEquiv

/-- Pins cuts out precisely one class. -/
lemma Pins.iff [FinitePast J] (p : Pins W T X) (counts : Detects W) :
    Pins W T Y ↔ DQRel X Y :=
  ⟨p.dq counts, p.of_dq⟩


/-! ### Tests: length readout (no need for W) -/

variable {len : D → ℝ} {fin : D → Prop}
open Layers.Tests

def tally (l : D → ℝ) (Z : D) : ℕ := ⌊Real.exp (l Z)⌋₊

omit [Abelian D] [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W] in
lemma meter (m : Measures W len fin) : Quizzes.Meter W (tally len) := by
  intro M finite Z e
  rw [tally, (m.reads M finite Z e).2, Real.exp_log, Nat.floor_natCast]
  exact_mod_cast Nat.card_pos

/-- Only needs length measurements on the indicated solutions. -/
def Screen (l : D → ℝ) (T : Net J R D) (X : Chain J R) : Prop :=
  Wire.Pass (Wire.scan Wire.single (tally l) T) X

lemma Pins.screen (p : Pins W T X) (m : Measures W len fin) : Screen len T X :=
  Wire.passes W (meter m) p.finite p.relates

lemma Pins.solved (p : Pins W T X) (m : Measures W len fin)
    {I : Type} [SmallCategory I]
    {L : Type u} [Category.{0} L]
    (b : I ⥤ L ⥤ J) (q : Wire.Checks L R I) :
    fin (q.solution (Wire.traceOf b T)) ∧
    len (q.solution (Wire.traceOf b T)) = Real.log (q.count (Wire.base b X)) := by
  obtain ⟨e⟩ := q.linked (Wire.base b X) W _ (Wire.on_wire b W p.relates).some
  rw [← q.card]
  exact m.reads _ (q.finite _ (Wire.base_fin b p.finite)) _ e

lemma Pins.key [FinitePast J] (p : Pins W T X) (m : Measures W len fin) :
    Screen len T Y ↔ DQRel X Y := by
  refine ⟨fun k => ?_, fun h => (p.of_dq h).screen m⟩
  obtain ⟨_, f, g, hf, hg⟩ := Wire.recover FinitePast.finite (p.screen m) k
  exact (DQRel.step f hf).symm.trans (.step g hg)

namespace Studio

variable {t : Almanac S r} {e : Route (art S r W) pg}
  {d : ℤ}
  (s : Studio t e d len fin)

section

variable [FinitePast J] {lo hi : J → ℤ}

/-- Screen with a ticket detects exactly correct answers. -/
theorem finite_screen {x : Inputs K S R J} {b : Bound x lo hi} {h : SmallInput x}
    (tick : Ticket t d (listenAll K S J) (finiteList b h)) (Y : Chain (J × Arms K S) R) :
    Screen len (s.net tick) Y ↔ Reads r b none Y :=
  (s.finite tick).key s.measures

end

/-! ### Two examples: simultaneous recovery and lengths -/

section

open Book
variable (I : Type) [Category.{0} I] [FinitePast I]

-- Use even on the Book of all finite inputs. Read their triangles
-- and SES boundaries simultaneously. Here the wired result.
theorem all_wired :
    let b := taut_bound I (fun M : Domain K S R => Good S M)
    let p := slots (Book I (fun M : Domain K S R => Good S M)) I
    let tickets := Ticket t d (listenAll K S _)
      (finiteList (b.reindex p) ((taut_small K S R I).reindex p))
    let pal := Palette.auto (SPlace K S) D
    Nonempty tickets ∧ (∀ tick : tickets,
      Matches (localizationTriangle r b none ⋙ Palette.star (forgetAb R ⋙ W))
        ((pal.amplify _).obj (s.net tick).diag)) := by
  intro b p tickets pal
  constructor
  · exact s.ticket ..
  · intro tick
    exact ReadsPost.allTri b ((s.finite tick).readsPost ..) pal

open Tint

-- Read integral compact cohomology from cohomology lengths in the fiber of
-- localization on all finite precisions.
theorem compact_by_length {p : Nat.Primes} (hp : p ∈ S) {x : LatticeBd K S p} {b c : ℤ}
    (h : Scope x b c)
    (tick : ∀ n, Ticket t d (listenAll K S _)
      (finiteList (bound hp h n) (Tint.small hp x n))) :
    Read (Palette.auto _ _) (fun n => (s.net (tick n)).diag) len fin Node.compact b
      ((runLat (compact S ℤ_[p] r)).obj x) :=
  readCompact hp _ s.measures h (fun n => (s.finite (tick n)).readsPost ..)

end

end Studio

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
