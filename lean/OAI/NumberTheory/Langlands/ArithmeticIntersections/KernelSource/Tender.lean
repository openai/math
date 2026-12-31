module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Bargain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTail

/-!
# Optimizer tenders

Asymptotic use of the lot estimate. This is where we choose the
parameters in order (small width shift, wide tape, focused slot).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac NNReal Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {k : KernelSource R G}

variable (k)

/-- Predicate for admissible eyewitness cuts over the tape. -/
abbrev Clerk (A : R.Bundle) :=
  (w : ℝ) → 0 < w → ((k.T w).tensor A).Cut → Prop

/-- Observers bank nearly expected Euler amounts on arbitrarily wide tapes. -/
def Upfront (A : R.Bundle) (N : k.Clerk A) (U : Sb A.obj) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ᶠ w in atTop, ∃ (hw : 0 < w) (F : Filter (Profile G)),
    F.NeBot ∧ F ≤ k.focusing w 1 ∧
      ∃ n : Sb ((k.T w).tensor A).obj,
        N w hw (((k.T w).tensor A).fiber n) ∧ k.Obs F w U n ∧
          k.mult * R.chi w U.obj ≤ R.rk n.obj + η

section

variable {k} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    [T2Space G] [SecondCountableTopology G] [R.Ambient] [FocusSlopeAPI]
    (hk : k.Good s m)
include hk


lemma Good.slot_deviation {w : ℝ} (hw : 0 < w)
    {F : Filter (Profile G)} (hF : F ≤ k.focusing w 1) :
    Tendsto (fun f => (k.slot w f).dAbs w / f.mass) F (𝓝 0) := by
  refine (hk.tendsto_dAbs_residue hw hF).congr' ?_
  filter_upwards [(aims_of_le hF).rational hk.toRankLaws hw tendsto_const_nhds] with f hr
  rw [TimeGroup.scale_one, mul_one,
    (k.slot w f).dAbs_iso (k.residue w f) (.ofEq (slot_eq_residue hr))]

end

/-- A blocked lot violates the gross asymptotic estimate. We abstract
the impossibility as an inequality about rank-normalized error. -/
def Blocked [R.Coherent] (A : R.Bundle) (J : CutTilt A.Cut)
    (x : A.Cut) (w : ℝ) (n : ((k.T w).tensor A).Cut) (ε : ℝ) :=
  ∀ f : Profile G, 0 < f.mass → f.mass ≤ w →
    ∃ g : Mor (k.T f.mass).gen (k.T w).gen,
      g.pull (k.ker w f) = ⊥ ∧
      ∀ t, (k.T f.mass).rank * ε ≤
        dist (k.lot A J f g n t) ((tLeft (k.T f.mass).gen).sub x)


variable {k} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    [T2Space G] [SecondCountableTopology G] [R.Ambient] [FocusSlopeAPI]
    [DeviationAPI] [ChargeTensorAPI]
    (hk : k.Good s m)
    (A B : R.Bundle) (J : CutTilt A.Cut)
    {i : Mor B.obj A.obj} (hi : i.Monic)
include hk hi

private lemma blocked_le
    {w δ v ε η : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ) (hv : v + δ + 1 ≤ w)
    {F : Filter (Profile G)} [F.NeBot] (hF : F ≤ k.focusing w 1)
    {n : Sb ((k.T w).tensor A).obj} (hn : k.Obs F w i.range n)
    (hη : 0 < η)
    (h : k.Blocked A J (A.highBid B J i v) w (((k.T w).tensor A).fiber n) ε) :
    let d := dist (A.highBid B J i (v+δ+δ)) (A.highBid B J i v)
    δ * (k.mult * ε) ≤
      (2+δ)*(η+(k.mult*R.capacity w i.range.obj - R.rk n.obj + η)) +
        δ * (k.mult * d) := by
  intro d
  have hd := ((hk.slot_deviation hw hF).mul_const B.rank).const_mul 4
  have hc := (hk.tendsto_capacity_moment_slot hw hF i.range.obj).sub
    ((mass_norm_one hF).mul_const (R.rk n.obj))
  have ht := (hd.add (((hc.add_const η).const_add η).const_mul (2+δ))).add_const
    (δ * (k.mult * d))
  rw [TimeGroup.scale_one, mul_one, one_mul, zero_mul, mul_zero, zero_add] at ht
  apply ge_of_tendsto ht
  have aim := aims_of_le hF
  filter_upwards [aim.mass_pos, aim.mass_lt tendsto_const_nhds hw,
    aim.rational hk.toRankLaws hw tendsto_const_nhds, hk.eventually_ker_eval hw hF hn.ambient,
    hn.owes η hη]
    with f hp hfw hr ker owes
  have hu : (k.T f.mass).rank = k.mult * f.mass := hk.source.rank hp.le
  have eq : (k.slot w f).rank = k.mult * f.mass := by
    rw [Bundle.rank_eq_rk]
    exact hk.toRankLaws.rk_slot hfw.le hr
  obtain ⟨g,hg,hbg⟩ := h f hp hfw.le
  obtain ⟨t, ht'⟩ := lot_estimate A B J hi hδ hv hr hn.tape
    (A.neutral_iff.mpr hn.ambient) hn.neutral ker owes
    (le_of_eq (add_sub_cancel _ _).symm) g hg (hu.trans eq.symm)
  have he := (mul_le_mul_of_nonneg_left (hbg t) hδ).trans ht'
  rw [hu, eq, hn.neutral.chi] at he
  field_simp
  linear_combination he

theorem Good.upfront_tender
    {N : k.Clerk A} (h : k.Upfront A N i.range)
    (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w, ∃ (hw : 0 < w), ∃ n, N w hw n ∧
      ∃ f : Profile G, 0 < f.mass ∧ f.mass ≤ w ∧
        ∀ g : Mor (k.T f.mass).gen (k.T w).gen,
          g.pull (k.ker w f) = ⊥ →
          ∃ t, dist (k.lot A J f g n t)
            ((tLeft (k.T f.mass).gen).sub (A.highBid B J i v)) < (k.T f.mass).rank * ε := by
  obtain ⟨δ,hδ,he⟩ := A.highBid_close B J i v hε
  let d := dist (A.highBid B J i (v+δ+δ)) (A.highBid B J i v)
  have hg : δ * (k.mult * d) < δ * (k.mult * ε) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left he hk.source.mult_pos) hδ
  have slack : ∃ η : ℝ, 0 < η ∧
      (2+δ)*(η+(η+η+η)) + δ * (k.mult * d) < δ * (k.mult * ε) := by
    have ht : ContinuousAt (fun η => (2+δ)*(η+(η+η+η)) + δ * (k.mult * d)) 0 :=
      by fun_prop
    exact (eventually_mem_nhdsWithin.and
      (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.eventually
        (gt_mem_nhds (by simpa using hg)))).exists
  obtain ⟨η,hη,slack⟩ := slack
  have tail := (R.tendsto_capacity_sub_chi i.range.obj).const_mul k.mult
  rw [mul_zero] at tail
  obtain ⟨w, ⟨hw,F,hne,hF,n,hN,hn,rank⟩, hv, htail⟩ := ((h η hη).and_eventually
    ((eventually_ge_atTop (v+δ+1)).and (tail.eventually (gt_mem_nhds hη)))).exists
  refine ⟨w, hw, _, hN, ?_⟩
  by_contra! hb
  have hlo := blocked_le hk A B J hi hw hδ.le hv hF hn hη hb
  change k.mult * (_ - _) < η at htail
  apply slack.not_ge
  apply hlo.trans
  dsimp only [d]
  gcongr
  linarith only [rank, htail]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
