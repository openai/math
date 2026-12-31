module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Chamber.Null
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Thread

/-!
# Invariance under rich nulls

On a rich test profile Q the opposing kernel's energy is unchanged.
Use monotonicity of the defect to express its vanishing at a pure
pair as a one-sided bound at infinity. The matching energies give
exactly that bound. Exhaustion handles all Q; masks are split off
by rank. This completes the local invariance theorem.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter _root_.Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI]

namespace Chamber

open Ctx

variable [HighAPI] [ChargeTensorAPI] [FocusSlopeAPI]
  {M : Source s} {P : LProfile G} (hs : s.OptimizerLaws)
include hs

/-- Pure-pair invariance for a test profile Q if the energies match. -/
lemma strand_test (hc : Cost M P 0) (Q : LProfile G)
    (h : ∀ k, 0 < k → ∃ e, dKernel M Q k = dModel M Q k e ∧
      dKernel M (Q+P) k = dModel M (Q+P) k e) (a b : ℝ) :
    strand M (a+P.moment) (b+P.mass) (Q+P) = strand M a b Q := by
  rcases le_or_gt b Q.mass with hb|hb
  · rw [strand_zero _ _ _ Q hb]
    exact strand_zero _ _ _ _ (by rw [LProfile.mass_add]; gcongr)
  let k := b - Q.mass
  have hk : 0 < k := sub_pos.mpr hb
  obtain ⟨e,h₁,h₂⟩ := h k hk
  have e₁ := strand_asymptote M b Q hk (sub_add_cancel _ _).symm h₁
  have eb : b+P.mass = k + (Q+P).mass := by rw [LProfile.mass_add]; dsimp [k]; ring
  have e₂ := (strand_asymptote M _ _ hk eb h₂).comp
    (tendsto_atTop_add_const_right atTop P.moment tendsto_id)
  have lim : Tendsto (fun v =>
      strand M (v+P.moment) (b+P.mass) (Q+P) - strand M v b Q) atTop (𝓝 0) := by
    have hh := (e₂.sub e₁).add_const (P.moment * (M.k.mult*k))
    rw [LProfile.moment_add] at hh
    convert hh using 1
    · ext v; simp only [Function.comp_apply, id_eq]; ring
    · congr 1; ring

  let T : Room R := one
  have d := jump_defect (T := T) (fun i => Empty.elim i) hc hs b
  let C : Chamber s T := single (Trace.nil T) Q
  have hr : T.space.rank = 1 := R.rank_unit
  have eq (v : ℝ) :
      strand M (v+P.moment) (b+P.mass) (Q+P) - strand M v b Q =
        jump M P b C v := by
    simp [jump, eff, C, single_val, Trace.nil, hr]
  rw [← sub_eq_zero, eq]
  exact le_antisymm (ge_of_tendsto lim <|
    (eventually_ge_atTop a).mono fun v hv => (d.mono C hv).trans_eq (eq v).symm)
    (d.nn C a)

variable (h : RichNull M P)
include h

lemma strand_eq (Q : LProfile G) (a b : ℝ) :
    strand M (a+P.moment) (b+P.mass) (Q+P) = strand M a b Q := by
  obtain ⟨F,hf,ht,ok⟩ := h.rich Q
  refine tendsto_nhds_unique ?_ (strand_tendsto M a b Q hf ht)
  refine (strand_tendsto (F := fun n => F n + P) M _ _ (Q+P) ?_ ?_).congr
    fun n => strand_test hs h.cost _ (ok n) a b
  · exact fun _ _ ha z => add_le_add (hf ha z) le_rfl
  · exact fun z => (ht z).add_const _

variable {T : Room R}

lemma jump_single (b : ℝ) (L : Trace T) (Q : LProfile G) (a : ℝ) :
    jump M P b (single L Q) a = 0 := by
  have hz := strand_eq hs h 0 a b
  rw [zero_add] at hz
  rw [jump, eff, single_val, single_val, strand_eq hs h, hz, add_zero, sub_self]

variable (hn : T.Neutral)
include hn

/-- Invariance under adding a rich null to the common profile of a chamber,
using effective coordinates. -/
lemma invariant (C : Chamber s T) (a b : ℝ) (Q : LProfile G) :
    C.eff M a b (Q+P) = C.eff M a b Q := by
  have hz : C.eff M a b Q = (C.absorb Q).val M (a+Q.moment) (b+Q.mass) 0 := by
    rw [val_absorb, add_zero]
  rw [hz, ← eff_absorb, ← sub_eq_zero]
  -- Work on the chamber absorbing Q.
  change jump M P _ _ _ = 0
  refine (jump_defect hn h.cost hs _).vanishes _ ?_
    (fun W => jump_right hn h.cost W _ _) (fun q => jump_single hs h _ q.mask q.Q _) _
  intro W
  simpa only [LProfile.rev_rev] using jump_left hn h.rev W (b+Q.mass) (a+Q.moment)

end Chamber

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
