module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HubLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Portable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Refresh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltSeq.TiltTrickSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProfitUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Resources.ResourcesMap

/-!
# Plate compactness and refreshing via hub limits
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith Filter
open scoped Topology

variable {ι : Type} {U : UFrame ι}
  {O : Arith} {Z : Zone O}

theorem HubLimit.usc {h : ι → Hub O} {k : Hub O} (l : HubLimit U h k)
    {P : ∀ i, (h i).R.Bundle} {Q : k.R.Bundle} (b : Bridge l.core.pass P Q) :
    (l.plateLimit b).Usc P Q := by
  intro A x a ha ht
  obtain ⟨c, _, hc⟩ := EReal.exists_between_coe_real ha
  obtain ⟨y, hy⟩ := (l.plate b A).exists_Cut_of_tight
    (tight_of_bdd (A := fun i => (h i).obj (P i) A) x c (ht.eventually (le_mem_nhds hc)))
  exact ⟨y, (l.rel_plateLimit b).mpr hy, hy.upper ht⟩

theorem Zone.Stable.portable [LimitsAPI] [DiagonalFamilyAPI] [Full O] [Trimmed O]
    (stable : Z.Stable) : Z.Portable := by
  intro ι U _ h hz P hr hd
  obtain ⟨k, kz, ⟨l⟩⟩ := stable.limit U hz
  have ui := UI.of_dAbs ⟨1, .of_forall fun i => (hr i).le⟩ hd
  let b := l.core.bridge ui
  have rq : (l.core.bundle ui).rank = 1 :=
    tendsto_nhds_unique b.tendsto_rank (tendsto_const_nhds.congr fun i => (hr i).symm)
  have nq : (l.core.bundle ui).Neutral :=
    (Bundle.neutral_iff_dAbs _).mpr (tendsto_nhds_unique
      (b.tendsto_dAbs tendsto_const_nhds) hd)
  exact ⟨k, kz, ⟨_, rq, nq⟩, l.plateLimit b, l.usc b⟩

/-! ## Refreshing -/

private theorem tight_paid {R : Arith} [Full R]
    (A : R.Bundle) (B : ι → R.Bundle)
    (bonus : A.Cut → ℝ) (f : ∀ i, A.Cut → (B i).Cut)
    (pay : ∀ i x, A.d x + ↑(bonus x) ≤ (B i).d (f i x))
    (isom : ∀ i x y, dist (f i x) (f i y) = dist x y)
    (x : A.Cut) :
    Tight U B (fun i => f i x) := by
  refine (tight_iff _).mpr fun ε hε => ?_
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (A.visible_of_dense x) ε hε
  have ne := Bundle.d_ne_bot.mpr hy
  obtain ⟨c, _, hc⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr ne)
  refine ⟨c + bonus y, fun i => f i y, .of_forall fun i => ⟨?_, by rwa [isom]⟩⟩
  rw [EReal.coe_add]
  exact (add_le_add_left hc.le _).trans (pay i y)

private theorem fresh_of_paid {h k : Hub O} (l : HubLimit U (fun _ => h) k)
    (P : h.R.Bundle) (J : CutTilt P.Cut)
    (N : ι → Form P.gen) {Q : k.R.Bundle} (b : Bridge l.core.pass (fun i => (N i).rep) Q)
    (hp : Q.degree.profit = (P.degree + J.degree).profit)
    (bare_pay : ∀ i (x : P.Cut), P.d x + ↑(J.bonus x) ≤ (N i).rep.d x)
    (pay : ∀ (A : O.B) i (x : h.Cut P.gen A),
      (h.obj P A).d x + ↑((J.refMap (tRight (h.F A)).sub).bonus x) ≤
        (h.obj (N i).rep A).d x) :
    Nonempty (Hub.Fresh U h P J k Q) := by
  choose raw hr using fun x : P.Cut =>
    b.exists_Cut_of_tight
      (tight_paid P (fun i => (N i).rep) J.bonus (fun _ x => x) bare_pay (fun _ _ _ => rfl) x)
  choose lift hl using fun (A : O.B) (x : h.Cut P.gen A) =>
    (l.plate b A).exists_Cut_of_tight
      (tight_paid (h.obj P A) (fun i => h.obj (N i).rep A)
        (J.refMap (tRight (h.F A)).sub).bonus
        (fun _ x => x) (pay A) (fun _ _ _ => rfl) x)
  exact ⟨{
    L := l.plateLimit (P := fun i => (N i).rep) b
    bare := raw
    lift := lift _
    pass p := (l.rel_plateLimit b).mpr (hl _ p)
    cyl_bare A x := (hl A _).unique ((hr x).tRight (l.diag.bridge A))
    bare_top := (hr ⊤).unique b.Cut_top
    bare_bot := (hr ⊥).unique b.Cut_bot
    rank x := tendsto_nhds_unique (hr x).tendsto_rk tendsto_const_nhds
    profit := hp
    d_bare x := (hr x).le_d (.of_forall fun i => bare_pay i x)
    d_lift x := (hl _ x).le_d (.of_forall fun i => pay _ i x)
  }⟩

theorem Zone.Stable.refresh [LimitsAPI] [DiagonalFamilyAPI] [Full O] [Trimmed O] [HaveTiltSeq]
    (stable : Z.Stable) (r : Resources O) : Z.Refresh := by
  intro h hz P J hJ
  obtain ⟨v, hv⟩ := (r.map h.strong).places
  obtain ⟨N, hp, ht, hb, hd⟩ := HaveTiltSeq.exists_seq v hv P J hJ
  obtain ⟨k, kz, ⟨l⟩⟩ := stable.limit UFrame.omega (fun _ => hz)
  have hp' := fun t => (hp t).mono_left UFrame.omega_le_atTop
  have ui : UI UFrame.omega (fun i => (N i).rep) := by
    refine UI.of_profit (P.degree + J.degree) ?_ ?_ hp'
    · rw [Sb.rk_top]
      exact tendsto_const_nhds
    · refine tendsto_const_nhds.congr fun i => ?_
      rw [← ht i, ← EReal.coe_eq_coe_iff, Degree.coe_total, Bundle.degree_apply, Bundle.d_top]
  let b := l.core.bridge ui
  exact ⟨_, UFrame.omega, inferInstance, k, kz, _,
    fresh_of_paid l P J N b
      (funext fun t => tendsto_nhds_unique (b.tendsto_profit tendsto_const_nhds) (hp' t))
      hb (fun A i => hd i (h.m.bundle A))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
