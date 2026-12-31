module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Strip.Series
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Temperature
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Product

/-! Supporting planes and deficits. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology Thin Desk Strip
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens]

/-! Deficits independent of scale resolution. -/

section
variable [VerticalSystem] {V : Venue}

namespace File

/-- Flattening criterion (and separation). -/
structure Smooth (F : File V) : Prop where
  sep : F.q.Separates
  slope : ∃ m, Span F.A (F.q.sheet none) m

variable [Kit V] {F : File V}

lemma smooth_total (t : F.A.Total) (sep : F.q.Separates) : F.Smooth :=
  ⟨sep, span_total t sep.cold⟩

namespace Smooth

variable (h : F.Smooth) (p : Nat.Primes) {m}
    (plane : Span F.A (F.q.sheet none) m)

include h plane

/-- The hot price constant term is minus the deficit. -/
lemma quote :
    (∀ {ρ}, F.A.Realizes ρ →
      Tendsto (fun σ ↦ F.q.sheet (some p) (project ρ σ) - m (project ρ σ))
        through (𝓝 (-F.deficit p))) ∧
    (∀ x, -F.deficit p ≤ F.q.sheet (some p) x - m x) := by
  let i : Vars F.A →ₗ[ℝ] Vars F.A := .id
  let sheet := F.q.sheet (some p)
  let y := shave sheet i m 0
  have duo := h.sep.duo (some p)
  have run {ρ} (r : F.A.Realizes ρ) :
      Tendsto (fun x ↦ sheet x - m x) (flow ρ) (𝓝 y) := by
    simpa [i, y, sheet] using duo.run (i := i) (plane r) 0

  have d : F.deficit p = -y := by
    have r := F.A.realizes_pick
    have z := ((plane r).run 0).sub (run r)
    simp only [add_zero, map_zero, zero_sub, sub_sub_sub_cancel_right] at z
    exact (tendsto_map'_iff.mp z).limUnder_eq
  rw [d, neg_neg]
  refine ⟨fun r ↦ tendsto_map'_iff.mp (run r), fun x ↦ ?_⟩
  simpa [y, i, sheet] using duo.step.upper (duo.funded (i := i) (plane F.A.realizes_pick)) x 0

omit plane

lemma loss {ρ} (r : F.A.Realizes ρ) :
    Tendsto (fun σ ↦ (F.pad ρ σ).loss p) through (𝓝 (F.deficit p)) := by
  obtain ⟨m, l⟩ := h.slope
  have cold := (l r).run 0
  rw [flow, tendsto_map'_iff] at cold
  have z := cold.sub ((h.quote p l).1 r)
  simp only [Function.comp_apply, add_zero, map_zero, sub_neg_eq_add, zero_add,
    sub_sub_sub_cancel_right] at z
  exact z

lemma summable : Summable F.deficit := by
  have lim p := h.loss p F.A.realizes_pick
  have nn p : 0 ≤ F.deficit p :=
    ge_of_tendsto (lim p) (Eventually.of_forall fun _ ↦ (Kit.nice h.sep _).loss_nonneg p)
  refine summable_of_sum_le (c := F.q.cost) nn (fun S ↦ ?_)
  exact le_of_tendsto (tendsto_finsetSum S fun p _ ↦ lim p)
    (Eventually.of_forall fun _ ↦ Kit.sum_loss h.sep _ _)

end Smooth

end File
end

/-! Stripping along step inputs then remaining scales. -/

variable [VerticalSystem] {V : Venue}
variable {I : Type} [Finite I] {u : I → Bundle V}

namespace Step
variable (s : Step u)

abbrev RootVars (u : I → Bundle V) := Vars (base u)

def seed : RootVars u →ₗ[ℝ] Vars s.frame :=
  left (split (base u) s.tail)

def sprout : Vars s.tail →ₗ[ℝ] Vars s.frame :=
  right (split (base u) s.tail)

def sap (u : I → Bundle V) (i) (x : RootVars u) : Vars (u i).file.A :=
  x ∘ (@Sigma.mk _ (fun j ↦ (u j).file.A.C) i)

lemma seed_extra (x : RootVars u) : s.seed x ∘ s.extra = 0 := rfl

lemma seed_slot (x : RootVars u) (i) : s.seed x ∘ s.slot i = sap u i x := rfl

lemma root_realizes {ρ} (r : s.frame.Realizes ρ) :
    (base u).Realizes (ρ ∘ Sum.inl) := fun i j ↦ r (.inl i) (.inl j)

lemma seed_cut {ρ} (r : s.frame.Realizes ρ) (σ τ) :
    project ρ (stitch (seam (ρ ∘ Sum.inl)) σ τ) =
      s.seed (project (ρ ∘ Sum.inl) σ) + s.sprout (project (ρ ∘ Sum.inr) τ) :=
  stitch_before _ _ r σ τ

/-- Product pads, shifted by the prescribed offsets. -/
def gather (x : Vars s.frame) (g : ∀ i, Pad V (u i).file.L) :=
  stacked s.proj (fun i ↦ (g i).vert (s.offset i x))

lemma gather_rate (x : Vars s.frame) (g : ∀ i, Pad V (u i).file.L)
    (hn : ∀ i, (g i).Nice) :
    (s.gather x g).rate = ∑ᶠ i, (g i).rate := by
  rw [gather, stacked_rate _ _ (fun i ↦ (hn i).vert _)]
  simp only [Pad.rate_vert]

lemma gather_temp (x : Vars s.frame) (g : ∀ i, Pad V (u i).file.L)
    (hn : ∀ i, (g i).Nice) (θ) :
    temp θ (s.gather x g) = ∑ᶠ i, temp θ (g i) := by
  cases θ
  · exact s.gather_rate x g hn
  · simp only [temp]
    rw [gather, stacked_avg _ _ (fun i ↦ (hn i).vert _)]
    simp only [Pad.avg_vert]

variable [Kit V]

lemma board_seed (x : RootVars u) :
    s.file.q.board (s.seed x) =
      s.gather (s.seed x) (fun i ↦ (u i).file.q.board (sap u i x)) := by
  rw [s.board_idle (s.seed_extra x), s.board_incoming]
  rfl

variable (h : ∀ i, (u i).file.Smooth)
include h

lemma sheet_seed (θ) (x : RootVars u) :
    s.file.q.sheet θ (s.seed x) =
      ∑ᶠ i, (u i).file.q.sheet θ (sap u i x) := by
  rw [Quiver.sheet, s.board_seed, s.gather_temp _ _ (fun i ↦ Kit.nice (h i).sep _)]
  rfl

lemma seed_plane {m : ∀ i, Dial (u i).file.A.C}
    (plane : ∀ i, Span _ ((u i).file.q.sheet none) (m i)) :
    Span (base u) (s.file.q.sheet none ∘ s.seed)
      (cable (fun i ↦ (u i).file.A) m) := by
  rw [show s.file.q.sheet none ∘ s.seed = _ from funext (s.sheet_seed h none)]
  exact span_parallel _ plane

lemma seed_span :
    ∃ m, Span (base u) (s.file.q.sheet none ∘ s.seed) m := by
  choose m hm using fun i ↦ (h i).slope
  exact ⟨_, s.seed_plane h hm⟩

omit [Kit V] in
lemma sep_smooth : s.file.q.Separates := s.separates (fun i ↦ (h i).sep)

lemma extend_slope {m} (a : Span (base u) (s.file.q.sheet none ∘ s.seed) m) :
    ∃ l, Span s.frame (s.file.q.sheet none) l ∧ ∀ x, l (s.seed x) = m x :=
  span_before _ _ s.total (s.sep_smooth h).cold a

lemma smooth : s.file.Smooth := by
  obtain ⟨_, a⟩ := s.seed_span h
  obtain ⟨l, b, _⟩ := s.extend_slope h a
  exact ⟨s.sep_smooth h, l, b⟩

lemma deficit_le (p) :
    (∑ᶠ i, (u i).file.deficit p) ≤ s.file.deficit p := by
  cases nonempty_fintype I
  choose m plane using fun i ↦ (h i).slope
  obtain ⟨l, b, eq⟩ := s.extend_slope h (s.seed_plane h plane)
  let ρ := s.frame.pick
  let x := project (ρ ∘ Sum.inl)
  simp only [finsum_eq_sum_of_fintype]
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib]

  apply ge_of_tendsto (tendsto_finsetSum _ fun i _ ↦
    ((h i).quote p (plane i)).1 (s.realizes_slot s.frame.realizes_pick i))
  refine Eventually.of_forall fun σ ↦ ?_
  have low := ((s.smooth h).quote p b).2 (s.seed (x σ))
  rw [s.sheet_seed h, eq, cable_apply] at low
  simp only [finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib] at low
  exact low

lemma deficit_nil (nil : s.added = 0) (p) :
    s.file.deficit p = ∑ᶠ i, (u i).file.deficit p := by
  cases nonempty_fintype I
  simp only [finsum_eq_sum_of_fintype]
  have r := s.frame.realizes_pick
  apply tendsto_nhds_unique ((s.smooth h).loss p r)
  convert tendsto_finsetSum _ (fun i _ ↦ (h i).loss p (s.realizes_slot r i)) using 1
  funext σ
  rw [File.pad, s.file_q, s.outputs_eq, nil, Quiver.send_zero, add_zero, s.board_incoming,
    stacked_loss _ _ (fun i ↦ (Kit.nice (h i).sep _).vert _)]
  simp only [Pad.loss_vert, finsum_eq_sum_of_fintype]
  rfl

lemma phi_nil (nil : s.added = 0) :
    s.file.phi = ∑ᶠ i, (u i).file.phi := by
  cases nonempty_fintype I
  simp only [File.phi, nil, Quiver.cost_zero, add_zero, s.deficit_nil h nil,
    finsum_eq_sum_of_fintype, Finset.sum_sub_distrib]
  rw [Summable.tsum_finsetSum (fun i _ ↦ (h i).summable)]

end Step

lemma Generated.smooth [Kit V] {special : File V → Prop}
    (initial : ∀ F, special F → F.A.Total ∧ F.q.Separates)
    {F} (g : Generated special F) : F.Smooth := by
  induction g with
  | ordinary _ t h _ => exact File.smooth_total t h
  | special F h => exact File.smooth_total (initial F h).1 (initial F h).2
  | step _ s _ ih => exact s.smooth ih

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
