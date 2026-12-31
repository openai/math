module

public import OAI.Analysis.AsymptoticField.Hyperfinite.Basic
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall

/-!
# Tickets

Thicken a polynomial hyperfinite range of naturals into a set of
scalar *tickets* encoding the index as a locally constant function
on an open set. Useful to promote near-internality of a family to
joint regularity in the ticket and space variables by uniform bounds
on slice derivatives; see `regularOn_ticket`.

For example, one may apply regularity-preserving operations to the
ticketed family (e.g. implicit function, glueing), then specialize
tickets to individual indices while retaining near-internality of
families of derivatives (e.g. `RegFamily.slice`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite

open Set

variable [Scale]

namespace Hyper

def tickets (n : Hyper ℕ) : Set 𝓡 :=
  {x | ∃ i : Hyper ℕ, i < n ∧ ‖x - i.colNat‖ < 1}

def stub (n : Hyper ℕ) (x : 𝓡) : Hyper ℕ :=
  Classical.epsilon fun i => i < n ∧ ‖x - i.colNat‖ < 1

variable {n i : Hyper ℕ} {x y : 𝓡}

theorem ticket (hi : i < n) : i.colNat ∈ n.tickets :=
  ⟨i, hi, by simp⟩

theorem stub_spec (hx : x ∈ n.tickets) :
    n.stub x < n ∧ ‖x - (n.stub x).colNat‖ < 1 :=
  Classical.epsilon_spec (p := fun i => i < n ∧ ‖x - i.colNat‖ < 1) hx

private theorem read_stub (hi : i.Poly) (hd : ‖x - i.colNat‖ < 1)
    {u : RepresentativeSequence ℝ} (hu : Represents u x) :
    mk (fun j => ⌊u j + 1 / 2⌋.toNat) = i := by
  have h : |x - i.colNat| < 1 / 2 :=
    col_abs_lt (by norm_num) (by rwa [norm_div, norm_one, norm_ofNat_col, div_one])
  obtain ⟨p, e⟩ := via_int (repInt_round_near hu hi.colNat_mem h) hi.colNat_nonneg
  exact (p.colNat_inj hi).mp e

theorem Poly.stub_eq (hn : n.Poly) (hi : i < n) (hd : ‖x - i.colNat‖ < 1) :
    n.stub x = i := by
  obtain ⟨ha, hb⟩ := stub_spec (show x ∈ n.tickets from ⟨i, hi, hd⟩)
  obtain ⟨_, hu⟩ := exists_represents x
  exact (read_stub (hn.mono ha.le) hb hu).symm.trans (read_stub (hn.mono hi.le) hd hu)

theorem Poly.stub_ticket (hn : n.Poly) (hi : i < n) :
    n.stub i.colNat = i :=
  hn.stub_eq hi (by simp)

theorem Poly.same_ticket (hn : n.Poly) (hx : x ∈ n.tickets) (hd : ‖y - x‖ < 1) :
    y ∈ n.tickets ∧ n.stub y = n.stub x := by
  obtain ⟨ha, hb⟩ := stub_spec hx
  have d := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hd hb)
  rw [sub_add_sub_cancel] at d
  exact ⟨⟨_, ha, d⟩, hn.stub_eq ha d⟩

theorem Poly.ni_stub (hn : n.Poly) : NearlyInternalOn n.stub n.tickets := by
  refine ⟨fun _ t => ⌊t + 1 / 2⌋.toNat, fun _ x hx hu => ?_⟩
  obtain ⟨a, b⟩ := stub_spec hx
  exact read_stub (hn.mono a.le) b hu

theorem Poly.open_tickets (hn : n.Poly) : OpenRep n.tickets := by
  apply OpenRep.exists_proj
  have h : NearlyInternalOn (fun p : 𝓡 × Hyper ℕ => p.1 - p.2.colNat) (univ ×ˢ Iio n) :=
    NearlyInternalOn.id.fst.sub
      (NearlyInternalOn.colNat NearlyInternalOn.id.snd (fun _ hp => hn.mono (le_of_lt hp.2)))
  simpa [prod, preimage, Metric.ball, inter_def] using
    (OpenRep.univ.prod n.openRep_Iio).inter_preimage h (OpenRep.ball 0 1)

end Hyper

open Metric
attribute [local instance] ModelVectorSpace.ultraDist ModelVectorSpace.complete
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable [FiniteDimensional 𝓡 X]

-- Disc criterion when only the variation is bounded. Restrict to where
-- the value is also bounded; for large enough bounds these domains are
-- still stable under all the line tests. Regularity there glues.
private theorem regularOn_of_lines {f : X → Y} {U : Set X} {r A : ℝ}
    (h : OpenRep U) (hf : NearlyInternalOn f U) (hr : 0 < r)
    (line : ∀ x ∈ U, ∀ v, ‖v‖ ≤ r →
      (∀ t : 𝓡, ‖t‖ < 1 → x + t • v ∈ U) ∧ WDisc (f x) A (fun t => f (x + t • v))) :
    RegularOn f U := by
  let S (b : ℝ) := U ∩ f ⁻¹' ball 0 b
  suffices small : ∀ b, A < b → RegularOn f (S b) by
    let a (n : ℕ) := max (A + 1) n
    refine (regularOn_iUnion (fun n => h.inter_preimage hf (.ball 0 (a n)))
      (fun n => small _ ((lt_add_one A).trans_le (le_max_left _ _)))).mono ?_
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖f x‖
    exact mem_iUnion.mpr ⟨n, hx, mem_ball_zero_iff.mpr (hn.trans_le (le_max_right _ _))⟩
  intro b ba
  have dr : DiscRegion 𝓡 (S b) {v | ‖v‖ ≤ r} := by
    refine ⟨?_, ?_⟩
    · exact Filter.mem_of_superset (ball_mem_nhds _ hr)
        (fun _ hy => (mem_ball_zero_iff.mp hy).le)
    · intro x v hx hv t ht
      obtain ⟨m, w⟩ := line x hx.1 v hv
      refine ⟨m t ht, mem_ball_zero_iff.mpr ?_⟩
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt ((w.width ht).trans_lt ba) (mem_ball_zero_iff.mp hx.2))
  refine DiscMap.regOn (A := b) ?_ dr (hf.mono inter_subset_left)
  intro x hx v hv
  exact ((line x hx.1 v hv).2.mono ba.le).bdisc (mem_ball_zero_iff.mp hx.2).le

/-- Promote to a jointly regular family by reading the index from a ticket. -/
theorem regularOn_ticket {n : Hyper ℕ} (hn : n.Poly) {f : Hyper ℕ → X → Y}
    {U : Set X} (h : OpenRep U) (hf : NearlyInternalOn (Function.uncurry f) (Iio n ×ˢ U))
    {r A : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hu : ∀ x ∈ U, ball x r ⊆ U)
    (reg : ∀ i, i < n → RegularOn (f i) U)
    (jet : ∀ i, i < n → ∀ x ∈ U, CJetOffset {v | ‖v‖ ≤ r} (f i) x A) :
    RegularOn (fun z => f (n.stub z.1) z.2) (n.tickets ×ˢ U) := by
  refine regularOn_of_lines (A := A) (hn.open_tickets.prod h) ?_ hr ?_
  · exact hf.comp
      ((hn.ni_stub.comp NearlyInternalOn.id.fst (fun _ hx => hx.1)).prod NearlyInternalOn.id.snd)
      (fun _ hx => ⟨(Hyper.stub_spec hx.1).1, hx.2⟩)
  intro x hx v hv
  have w := WDisc.line x hv
  -- Decoded index is constant on each line test.
  have first t (ht : ‖t‖ < 1) :=
    hn.same_ticket hx.1 ((w.fst.lt hr ht).trans_le hr')
  refine ⟨fun t ht => ⟨(first t ht).1,
    hu _ hx.2 (mem_ball_iff_norm.mpr (w.snd.lt hr ht))⟩, ?_⟩
  have i := (Hyper.stub_spec hx.1).1
  refine (w.snd.of_cjet_offset hr ((reg _ i).mono (hu _ hx.2)) ?_).congr ?_
  · exact fun y hy => (jet _ i y (hu _ hx.2 hy)).offset.mono_set
      fun _ hp => mem_closedBall_zero_iff.mp hp
  · intro t ht
    rw [(first t ht).2]

end Hyperfinite

end

end OAI.Analysis.AsymptoticField
