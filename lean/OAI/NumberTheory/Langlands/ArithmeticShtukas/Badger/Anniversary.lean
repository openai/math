module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Weathered
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Photo
import OAI.NumberTheory.Langlands.ArcRYScale

/-!
# Annual poses

Coordinate at a Persona posing on the slot shape. Both sides can use the same finer badge,
backed by uniform axes and weather dates, thus billed coherently for any X,Y fees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}


open Supply Mandate Clearance

def lens (σ : ℝ) := σ⁻¹ * σ⁻¹

lemma axes {σ : ℝ} (pos : 0 < σ) {f : Face} {s : Schedule g.clock} {h : f → ℚ}
    (load : Load g.clock σ (fun a : f => s.color a) h) :
    ∀ j, ∃ x, g.clock.span
      (g.clock.polar (fun a : f => s.color a) x) = Pi.single j 1 ∧ ∀ i, |x i| ≤ lens σ := by
  intro j
  obtain ⟨x, atj, away, bound⟩ := load.lift j
  refine ⟨x, ?_, fun i => ?_⟩
  · funext k
    by_cases e : k = j
    · rw [e, atj, Pi.single_eq_same]
    · rw [away _ e, Pi.single_eq_of_ne e]
  · have sub : (h i : ℝ) ≤ ∑ a, (h a : ℝ) :=
      Finset.single_le_sum (f := fun a => (h a : ℝ))
        (fun a _ => pos.le.trans (load.base a)) (Finset.mem_univ i)
    exact (le_inv_mul_iff₀ pos).mpr ((bound i).trans <| sub.trans <| by
      simpa using (le_inv_mul_iff₀ pos).mpr load.total)

open scoped Ac
open Supply Rush Lander Author Emission

variable {a : Census} {u : ℕ}
variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {shelf : Album x U} {t : shelf.Snap}

open Mountain Latitude

variable {y : ℕ → g.setup.QuakeShape} (p₀ : Persona shelf y)

/-- Override Site shape for definally annual personas. -/
abbrev session (stay : p₀.site.annual.s.Stays p₀.site.t.venue) : Persona shelf y :=
  { p₀ with site := p₀.site.annual, stay }

variable (stay : p₀.site.annual.s.Stays p₀.site.t.venue)
  {D₀ : Domain g.clock} {o : Thermo p₀.twin}
  (sun : (session p₀ stay).Weathered D₀ o)

include sun

lemma Annual.axes (d : Bool) :
    let f := g.arcDial l (p₀.site.side d) (p₀.site.t.sched.paint _)
    f.Valid ∧ f.Basis (lens D₀.σ) := by
  have good := sun.playing.good
  refine g.arc_axes l ?_ (fun i hi => ?_) ?_
  · cases d
    · exact ⟨_, p₀.site.i.property⟩
    · exact ⟨_, p₀.site.j.property⟩
  · have hi' : i ∈ p₀.site.F := by
      cases d
      · exact p₀.site.left hi
      · exact p₀.site.right hi
    exact ⟨good.strict hi' _, good.spread hi'⟩
  · have pos : 0 < D₀.σ := sun.ordered.domain.pos
    cases d
    · exact Badger.axes pos sun.sunny.red.left
    · exact Badger.axes pos sun.sunny.red.right

variable {p₀ stay}

lemma Annual.date (warm : ∃ q, P.Warm q ∧ q.d = g.clock.totalDim)
    {b : Badge g l} (z : p₀.site.s.q.tag = b.z) (d : Bool) :
    b.Date p₀.snap (p₀.site.s.slot d) (p₀.site.side d) := by
  have sub : p₀.site.side d ⊆ p₀.site.F :=
    match d with
    | false => p₀.site.left
    | true => p₀.site.right
  refine ⟨Badge.poses_at p₀.site sun.playing.good z d, (Annual.axes p₀ stay sun d).1,
    ?_, sun.ci, ?_⟩
  · obtain ⟨f, clear, big⟩ := sun.playing.clear
    exact ⟨f, clear, sub.trans big⟩
  · have ne : (p₀.site.side d).Nonempty := by
      cases d
      · exact ⟨_, p₀.site.i.property⟩
      · exact ⟨_, p₀.site.j.property⟩
    obtain ⟨q, w, eq⟩ := warm
    rw [← eq]
    exact ⟨_, sun.playing.age w ne sub⟩


open AG Space

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k g.n g.Emb]
  [Orientation l.ground.k]
  [ChainOrientation p l.ground.k g.n g.Emb]
  [TileOrientation p l.ground.k g.n g.Emb]
  [WTProgram (l.roster Unit)]
  [HaveLocale]

variable [Serre.Available.{0}]

variable [WTCoarsenAPI (l.roster Unit)]
open Lab
variable [BookLaw] [SealLaw] [DayLaw]
variable [Bunker.EstateAPI l.ground]
variable {M : Medal g l} {b : Badge g l} {r : Sash g l u}

theorem Annual.earn
    (warm : ∃ q, P.Warm q ∧ q.d = g.clock.totalDim)
    (hired : r.Hired a) (clerk : shelf.Clerk (a.emblem l))
    (rule : M.Rule a u) (v : M.Voucher a u b)
    (z : p₀.site.s.q.tag = b.z)
    (d : Bool) (yr : shelf.run.years.Layouts)
    (grow : (shelf.run.years.resize yr).Grown U shelf.run.buttons (fun _ => g.clock.totalDim)
      (p₀.site.side d) p₀.m)
    (n : Seal.Mode) (w : l.Weight) :
    M.play.salary (((session p₀ stay).photo (b.head p₀.site) d).salary yr n) (l.weightsUnit w) =
      ((r.photo p₀.snap (p₀.site.s.slot d) (p₀.site.side d)).salary yr n).income ()
        (g.clock.totalDim / 2) 0 (g.grant l w) := by
  have date := Annual.date sun warm z d
  symm
  refine (v.exchange rule hired clerk (date.global v.toGood hired)
    (date.fine v.toGood) date.valid grow n w).trans ?_
  have eq : p₀.snap.t.venue.tag (p₀.site.s.slot d) = p₀.site.s.q.tag :=
    Badge.stamp_at p₀.site sun.playing.good d
  rw [eq]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger
