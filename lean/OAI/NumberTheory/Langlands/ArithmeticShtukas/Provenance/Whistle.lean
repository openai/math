module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Ensemble

/-!
# Movement credentials along physical routes

The junction: distance tends to zero from active leg.
Whistle: this computes the movement; plus it is valid,
plus ordinary kernels move (plus signed pullback).

In particular Whistle entails Passes for `score (pipe ...)`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications Couture WireSys Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N} [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (h : Hallway M g) (d : RankDress X.op M) (b : U.Branch V)
  (w : J → Look M Y) (p : Route I J X Y)

/-- Costumes for this era of looks. -/
abbrev pitBand : Costume.Yearly g.costumer ((B.script S Y).theme J) :=
  fun j => h.actor (w j)

abbrev pros : Costume.Yearly g.costumer ((B.script S X).theme I) :=
  pitBand h fun _ => h.look d

abbrev pipe :
    ∀ i, Chime (pros (I := I) h d i) (h.look d).v (pitBand h w) (fun j => (w j).v) :=
  fun i => facet (b.over i) ((Route.legs p d w) i)

abbrev tune : Exam (h.years (fun _ : I => h.look d)) (h.years w) :=
  score (pipe h d b w p)

variable [Serre.Available.{0}]

/-- Movement credentials in this era. -/
abbrev Whistle : Prop :=
  Ensemble (pipe h d b w p) (h.shift d b w p)

variable {h d b w p}

lemma whistle [RankQuotients.{0}] (s : h.Done d b w p) :
    Whistle h d b w p := by
  filter_upwards [s] with i t
  have c : Crystal (b.over i) (Route.legs p d w i) :=
    d.crystal_ascent _ (fun j => (w j).y) (fun j => (w j).v)
      (fun j => (w j).shine) (p i) t.crystal
  refine ⟨c.valid, ?_⟩
  exact sounding (pipe h d b w p i)
    (fun _ _ _ => h.tour_tracks d w (p i)) t.permit t.printed

variable (h d b w p)

omit [Serre.Available] in
/--
Pipe formula on any cut opened in battery slot e.
Always a possible opening: RankDress.direct_full.

Move the open cut by the physical spec (on the wire tensored with
battery, still a global wire), then actually specialize (& close) in
the same battery slot at destination.
-/
lemma piper
    (i : I) (A : B.N.op) (e : book.Chart)
    (z : X.op.pred (M.bat e ⊗ₒ A)) (s : ∀ j, (w j).sys.pred A) :
    (pipe h d b w p i).rel (d.direct.close e z) s ↔
      Tendsto (fun j => dist
        ((w j).shine.amp.close e ((w j).shine.step.sp ((p i j).op.sp z)))
        (s j))
        (b.over i).f (nhds 0) := by
  have a (j) : (Route.legs p d w i j).sp (d.direct.close e z) =
      (w j).shine.amp.close e ((w j).shine.step.sp ((p i j).op.sp z)) :=
    Amplifier.liftSpec_close ..
  change Tendsto
    (fun j => dist ((Route.legs p d w i j).sp (d.direct.close e z)) (s j))
    _ _ ↔ _
  simp only [a]

omit [Serre.Available] in
lemma piper0
    (i : I) (A : B.N.op) (z : X.op.pred A) (s : ∀ j, (w j).sys.pred A) :
    (pipe h d b w p i).rel ((h.look d).special.sp z) s ↔
      Tendsto (fun j => dist ((w j).special.sp ((p i j).op.sp z)) (s j))
        (b.over i).f (nhds 0) := by
  have a (j) : (Route.legs p d w i j).sp (d.direct.base z) =
      (w j).special.sp ((p i j).op.sp z) :=
    (Amplifier.liftSpec_base ..).trans ((w j).shine.path _)
  change Tendsto
    (fun j => dist ((Route.legs p d w i j).sp (d.direct.base z)) (s j))
    _ _ ↔ _
  simp only [a]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
