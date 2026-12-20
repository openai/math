module
public import OAI.NumberTheory.EllipticRank.Gate.Drum.Space
public import OAI.NumberTheory.EllipticRank.Gate.Drum.Beam

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Apex.Drum
open Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable {A : Problem ι} {R I : Type} {k : ℕ}
variable {f f' : E.Ω → X A R I k} {g : E.Ω → Y A R}

abbrev Paths (A : Problem ι) (z : A.Z) := {p : A.X × A.Y // A.edge p.1 p.2 z}

lemma slot_paths (A : Problem ι) (f : A.X → E.Ω → Bits k) (g : A.Y → E.Ω → Dig) (z) :
    A.slot f g z = ∑ᶠ p : Paths A z, beam (A.sz z) (f p.1.1) (g p.1.2) := by
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  unfold Problem.slot
  simp_rw [finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun p : A.X × A.Y => A.edge p.1 p.2 z) _ (by simp) (fun p => beam (A.sz z) (f p.1) (g p.2))

lemma output_paths (r i z) :
    (fun t => output A f g t r i z) =
      ∑ᶠ p : Paths A z, beam (A.sz z) (fun t => f t r i p.1.1) (fun t => g t r p.1.2) :=
  slot_paths A (fun x t => f t r i x) (fun y t => g t r y) z

lemma output_typed (tx : XTyped f) (ty : YTyped g) :
    ZTyped (output A f g) := by
  intro r i z
  rw [output_paths]
  exact typed_fin fun _ => beam.typed _ (tx ..).color (ty ..).color

variable [Finite R] [Finite I]

lemma output_add (tx : XTyped f) (tx' : XTyped f') (ty : YTyped g) :
    Agree (output A (f+f') g) (output A f g + output A f' g) := by
  refine agree_pi fun r => agree_pi fun i => agree_pi fun z => ?_
  change Agree _ ((fun t => output A f g t r i z) + fun t => output A f' g t r i z)
  rw [output_paths,output_paths,output_paths,← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact agree_fin fun _ => beam.add _ (tx ..).color (tx' ..).color (ty ..).color

lemma output_live (tx : XTyped f) (ty : YTyped g)
    {τ : E.lex.Trace} {G : Exact E.Ω} (h : τ.Live G f) (j : τ.Live G g) :
    τ.Live G (output A f g) := by
  refine Live.pi fun r => Live.pi fun i => Live.pi fun z => ?_
  rw [output_paths]
  exact live_fin fun p => beam.live _ (tx ..).color (ty ..).color
    (h.map fun f => f r i p.1.1) (j.map fun g => g r p.1.2)

lemma output_held (tx : XTyped f) (ty : YTyped g)
    {a b} (ran : A.Range a b)
    {d e c : ℝ} (eq : ∀ q ∈ Set.Icc a b, c ≤ d*(1-q) + e*q)
    {S : Realm E} (h : S.Held f d) (j : S.Held g e) :
    S.Held (output A f g) c := by
  refine .pi fun r => .pi fun i => .pi fun z => ?_
  rw [output_paths]
  refine holds_fin fun p => beam.holds _ (tx ..) (ty ..)
    (h.map fun f => f r i p.1.1) (j.map fun g => g r p.1.2) ?_
  intro x hx y hy m e
  have k := eq _ (ran _ _ _ p.2 x hx y hy m e)
  change x none + y none = 1 at e
  rwa [← e, add_sub_cancel_right] at k

/-- Propagate taps by the range of fuel shares. -/
lemma output_may (tx : XTyped f) (ty : YTyped g)
    {a b} (ran : A.Range a b)
    {d e c : ℝ} (eq : ∀ q ∈ Set.Icc a b, c ≤ d*(1-q) + e*q)
    (τ : E.lex.Trace) :
    τ.May (tap (output A f g) c) (tap f d + tap g e) := by
  apply may
  simp only [tap, Realm.has_add, Realm.has_tap]
  exact fun _ h => output_held tx ty ran eq h.1 h.2

lemma output_may_fee (tx : XTyped f) (ty : YTyped g)
    {a b} (ran : A.Range a b)
    {d e c δ : ℝ} (nn : 0 ≤ δ) (eq : ∀ q ∈ Set.Icc a b, c ≤ (d+δ)*(1-q) + e*q)
    (τ : E.lex.Trace) :
    τ.May (tap (output A f g) c) (tap f d + tap g e) (δ * xCap E A R I k) := by
  have s := (tx.cheap.climb τ (le_add_of_nonneg_right nn) (a := d)).up
    (Test.fst_le (T := tap g e))
  simpa using (output_may tx ty ran eq τ).trans (s.add (.le Test.snd_le))
