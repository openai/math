module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.LoanAPI.LoanAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ScheduleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Spine.SharedAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Spin.Field
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Loan.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen.Realize
import OAI.NumberTheory.Langlands.Rat
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.Tensor.ComparisonChange
import OAI.NumberTheory.Langlands.LocalFieldRealizations

/-!
# Assembling the loan

Label the Assay simultaneously by Spin requests, and by all issuable
parcel/scales. Multisite schedule stamps both on one Deck, so both Coupon
families redeem on a single common system. Widened assembly then supplies
all scales in a local system.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Loan

open _root_.NumberField Tensor LMS OC Spin _root_.Topology

lemma route_pure {F B : Type} [Field F] [NumberField F] {a : Assay F B}
    {U v} {S : LMS a.fabric.C} {X : Floor a S} (r : Route U v X) : S.Pure := by
  let e := X.emb (.geo 0)
  constructor
  intro A x hx
  unfold Centered
  rw [← e.dist_zero x, ← e.dist_zero, e.map_mul]
  have := r.pure 0
  exact Pure.centered (a.fabric.view (e x)) ((e.rk_map x).trans hx)

public theorem makes [CompletionTheory.{0}] [MultiScheduleAPI] : Spine → LoanAPI := by
  intro sp
  have supply := sp.supply
  cases sp
  constructor
  intro E _ _ r pool g c env elig
  obtain ⟨γ, _, H, _, d, _, u⟩ := Spin.uniform
  refine ⟨_, u, ?_⟩
  intro F _ s inj
  obtain ⟨v⟩ := inhabitedFinPlace F
  let f := g.over F.emb
  have law : f.MetricLaw .trivial :=
    env.geo.toMetricLaw.over (Tariff.compatible_trivial F.emb)
  have laws : f.HasLaws .finite := by
    intro ι w hw _ c hc
    obtain ⟨μ, l⟩ := env.geo.laws F.emb w hw
      (fun i => by cases w i <;> trivial) (fun _ => .id _) _
      (fun i => (w i).tariffAt_realizes (c i) (hc i))
    exact ⟨μ, l.localLaw, l.budget⟩
  obtain ⟨e, he, edge, poolI⟩ := env.plane
  obtain ⟨k, cover⟩ := env.cover
  let z := e Complex.I
  have hz : dist r.center z = 1 := by
    rw [Runway.center, ← edge, he.dist_eq]
    simp
  have far : Isometry r.far := by
    intro a b
    rw [← edge, ← edge, he.edist_eq]
    exact Complex.isometry_ofReal a b
  obtain ⟨G, old⟩ := MultiScheduleAPI.sheet (push s) far law hz
  obtain ⟨plane, align⟩ := MultiScheduleAPI.plane law e he edge
  -- Spin labels + issuable scales.
  let L := {q : Request // Good γ H d q}
  let I := Σ i, {t : ℝ // CanIssue (r.ofPrice f) pool (c.parcel i) t}
  choose n D onD issue using fun j : I => j.2.property
  obtain ⟨a, cancel⟩ := supply F (L ⊕ I)
  let p : L ⊕ I → ℕ+ := Sum.elim (fun q => q.val.size) n
  let l : Layout E p := ⟨Sum.rec (fun _ => .single z) D⟩
  have onPool : l.On pool := by
    rintro (q|i)
    · intro x hx
      obtain ⟨_, _, hne⟩ := Format.mem_support.mp hx
      by_contra h
      exact hne ((Format.single_eqAt z _ _ _).mpr fun hz => (h (hz.symm ▸ poolI)).elim)
    · exact onD i
  choose A₁ x₁ s₁ t₁ earn₁ using fun q : L =>
    q.property G _ plane (fun _ => (old.raw _).trans align.symm) a p (.inl q) rfl
  choose A₂ x₂ s₂ t₂ earn₂ using fun j : I => issue j a l (.inr j) onPool rfl
  let x : ∀ b, a.Page p ((Sum.elim A₁ A₂) b) := Sum.rec x₁ x₂
  obtain ⟨sym, deck, eqn, stamp⟩ := MultiScheduleAPI.deck
    v far law laws (push_top s) hz old cover onPool x (Sum.rec s₁ s₂) (Sum.rec t₁ t₂)
  have cost := CostAPI.law a (push_top s)
  obtain ⟨S, X, route, shops⟩ := RouteAPI.route cost deck
  have first := shops (.geo 0)
  rw [eqn] at first
  obtain ⟨Y, m, reach⟩ := first
  obtain ⟨factory⟩ := FlagAPI.factory cost route
  obtain ⟨R, complete, full, tr, ⟨input⟩, ⟨w, _, ⟨W⟩⟩, score⟩ :=
    Widen.assembly s inj factory
  obtain ⟨data, good, _⟩ := FromInput.realize input
  refine ⟨R, complete, full, tr, ?_, ⟨w, ?_⟩, data, good⟩
  · intro q hq
    let b : L ⊕ I := .inl ⟨q, hq⟩
    exact score (earn₁ ⟨q, hq⟩ sym (stamp.dominates b rfl) (stamp.single b rfl) Y S m reach)
  · intro i h pos
    refine wonPlace W ?_ pos
    filter_upwards [elig i F law] with t ht
    exact earn₂ ⟨i, t, ht⟩ G sym stamp.bulk (stamp.touch (.inr ⟨i, t, ht⟩))
      Y S m (route_pure route) reach

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Loan
