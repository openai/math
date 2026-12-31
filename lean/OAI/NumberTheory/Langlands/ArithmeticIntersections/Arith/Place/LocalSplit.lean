module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidTotal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow

/-!
# Local summand (Paper 2, splitting in fc:O7:decomposition)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open Filter
open scoped Ac Topology

variable {R : Arith} (v : Place R) (X : R.C)

namespace Summands

@[expose] public def outgoing (t : ℝ) : Sb X :=
  (v.raise (max t 0) X).ker
@[expose] public def incoming (t : ℝ) : Sb X :=
  (v.lower (-max t 0) X).range

public theorem outgoing_mono : Monotone (outgoing v X) := by
  intro s t h
  rw [outgoing, outgoing,
    ← v.raise_trans (le_max_right s 0) (max_le_max_right 0 h)]
  exact Mor.ker_le_seq ..

public theorem incoming_anti : Antitone (incoming v X) := by
  intro s t h
  rw [incoming, incoming,
    ← v.trans_lower (neg_le_neg (max_le_max_right 0 h)) (neg_nonpos.mpr (le_max_right _ _))]
  exact Mor.range_seq_le ..

variable [IsTorsion X]

def cost (t : ℝ) : ℝ := R.deg (v.reduce (-t) 0 X)

-- The through-image degree is the full degree less the window charge.
theorem through {a b t : ℝ} (h : a ≤ b) (e : b - a = max t 0) :
    R.deg (v.trans a b X).range.obj = R.deg X - cost v X t := by
  have short := R.deg_exact ⟨(v.proj a b X).ker.incl_monic, (v.proj a b X).exact_ker,
    v.proj_epic a b X⟩
  rw [v.deg_shift, IsTorsion.rk_eq X, zero_mul, add_zero] at short
  have e' : width (-t) 0 = width a b := by simp [width, e]
  rw [(v.proj_exact h X).range, cost]
  have same := v.deg_translate e' (⊤ : Sb (v.reduce (-t) 0 X))
  rw [OrderIso.map_top, R.deg_top, R.deg_top] at same
  rw [← same]
  exact eq_sub_of_add_eq short.symm

theorem rk_out (t) : Ranked.rk (outgoing v X t) = cost v X t := by
  have h := R.deg_exact (v.raise (max t 0) X).short_factor
  rw [rk_sb, outgoing, raise]
  rw [raise, (v.shiftUnit X).inv_epic.range_seq,
    through v X (le_max_right _ _) (sub_zero _)] at h
  exact (add_right_cancel (h.symm.trans (add_sub_cancel _ _).symm))

theorem rk_in (t) : Ranked.rk (incoming v X t) = R.deg X - cost v X t := by
  rw [rk_sb, incoming, lower, Mor.range_seq, R.deg_push_of_monic (v.shiftUnit X).hom_monic]
  exact through v X (neg_nonpos.mpr (le_max_right _ _)) (by simp)

-- Outgoing kernel on incoming image: charge increment.
theorem overlap (t) :
    Ranked.rk (incoming v X t ⊓ outgoing v X t) =
      cost v X (t+t) - cost v X t := by
  have a : -max t 0 ≤ 0 := neg_nonpos.mpr (le_max_right _ _)
  have b := le_max_right t 0
  have e : max t 0 - -max t 0 = max (t+t) 0 := by
    rcases le_total 0 t with p|p
    · rw [max_eq_left p, max_eq_left (add_nonneg p p), sub_neg_eq_add]
    · rw [max_eq_right p, max_eq_right (add_nonpos p p), sub_neg_eq_add, add_zero]
  have h := through v X (a.trans b) e
  rw [← v.lower_raise a b, Mor.range_seq, R.deg_push, ← incoming, ← outgoing,
    ← rk_sb, ← rk_sb, rk_in] at h
  linarith only [h]

end Summands

open Summands

variable [Complete R] [IsTorsion X]

@[expose] public def localPart : Sb X := ⨆ t, outgoing v X t
@[expose] public def remotePart : Sb X := ⨅ t, incoming v X t

public theorem summands_limit :
    Tendsto (outgoing v X) atTop (𝓝 (v.localPart X)) ∧
    Tendsto (incoming v X) atTop (𝓝 (v.remotePart X)) := by
  have := RankMetric.supConvergenceClass (Sb X)
  have := RankMetric.infConvergenceClass (Sb X)
  exact ⟨tendsto_atTop_iSup (outgoing_mono v X),
    tendsto_atTop_iInf (incoming_anti v X)⟩

-- Full cost belongs to the first summand; the increments at duration
-- doubling tend to zero. Thus the two summands meet trivially.
public theorem summands :
    IsCompl (v.localPart X) (v.remotePart X) ∧
    R.deg (v.localPart X).obj = v.total X ∧
    R.deg (v.remotePart X).obj = R.deg X - v.total X := by
  have := RankMetric.topologicalLattice (Sb X)
  obtain ⟨hout, hin⟩ := v.summands_limit X
  have hc : Tendsto (cost v X) atTop (𝓝 (v.total X)) := by
    apply tendsto_atTop_ciSup
    · intro s t h
      rw [← rk_out, ← rk_out]
      exact Ranked.rk_strictMono.monotone (outgoing_mono v X h)
    · exact ⟨Ranked.rk (⊤ : Sb X), Set.forall_mem_range.mpr fun t =>
        (rk_out v X t).symm.trans_le (Ranked.rk_strictMono.monotone le_top)⟩
  have q : R.deg (v.localPart X).obj = v.total X :=
    tendsto_nhds_unique (continuous_rk.continuousAt.tendsto.comp hout)
      (hc.congr fun t => (rk_out v X t).symm)
  have s : R.deg (v.remotePart X).obj = R.deg X - v.total X :=
    tendsto_nhds_unique (continuous_rk.continuousAt.tendsto.comp hin)
      ((tendsto_const_nhds.sub hc).congr fun t => (rk_in v X t).symm)
  refine ⟨?_, q, s⟩
  have d : R.deg (v.localPart X ⊓ v.remotePart X).obj = 0 := by
    rw [inf_comm, ← sub_self (v.total X)]
    apply tendsto_nhds_unique (continuous_rk.continuousAt.tendsto.comp (hin.inf_nhds hout))
    refine (((hc.comp (tendsto_id.atTop_add_atTop tendsto_id)).sub hc).congr ?_)
    exact fun t => (overlap v X t).symm
  refine ⟨disjoint_iff.mpr (R.eq_bot_of_deg_eq_zero d), codisjoint_iff.mpr ?_⟩
  have w := R.deg_sup_add_deg_inf (v.localPart X) (v.remotePart X)
  rw [d, add_zero, q, s, add_sub_cancel] at w
  by_contra hn
  exact (R.deg_strictMono (lt_of_le_of_ne le_top hn)).ne (w.trans (R.deg_top X).symm)

variable {X} {Y : R.C} [IsTorsion Y]

omit [Complete R] [IsTorsion X] [IsTorsion Y] in
theorem aligned (f : Mor X Y) {A B : Sb X} {C D : Sb Y}
    (h : IsCompl A B) (g : IsCompl C D)
    (a : f.push A ≤ C) (b : f.push B ≤ D) :
    f.push A = f.range ⊓ C := by
  rw [← f.push_top, ← h.sup_eq_top, f.push_sup,
    sup_inf_assoc_of_le _ a, disjoint_iff.mp (g.symm.disjoint.mono b le_rfl), sup_bot_eq]

/-- Functorial and exact: not only is each image contained in its
corresponding part, its image fills the original image there. Thus
at an exact node (incoming range = outgoing kernel) the same holds
on each summand, by meeting both sides with that part. -/
public theorem summands_exact (f : Mor X Y) :
    f.push (v.localPart X) = f.range ⊓ v.localPart Y ∧
    f.push (v.remotePart X) = f.range ⊓ v.remotePart Y := by
  have a : f.push (v.localPart X) ≤ v.localPart Y := by
    rw [Mor.push_le_iff]
    refine iSup_le fun t => ?_
    refine Mor.push_le_iff.mp (le_trans ?_ (le_iSup (outgoing v Y) t))
    rw [Mor.push_le_iff, outgoing, outgoing, ← Mor.ker_seq, v.raise_nat]
    exact Mor.ker_le_seq ..
  have b : f.push (v.remotePart X) ≤ v.remotePart Y := by
    refine le_iInf fun t => le_trans (f.push_mono (iInf_le (incoming v X) t)) ?_
    rw [incoming, incoming, ← Mor.range_seq, ← v.lower_nat]
    exact Mor.range_seq_le ..
  exact ⟨aligned f (v.summands X).1 (v.summands Y).1 a b,
    aligned f (v.summands X).1.symm (v.summands Y).1.symm b a⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
