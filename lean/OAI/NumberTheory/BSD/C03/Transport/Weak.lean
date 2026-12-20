module
public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.C09.Relax.WeakDefs
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits

/-!
# Pressure passage and recovery in abstract-degree form
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

theorem Limit.rankCompat {ι : Type*} {u : Ultrafilter ι} {k : ι → ℝ}
    {A : ι → Stage} {B : Stage} {P : Transport A B} [P.Exact] [∀ i, (A i).Full] [B.Full]
    (h : P.Limit u k) {X x} (l : P.Link X x) : BSD.RankCompat u k l.cut :=
  ⟨.of_forall (fun i => (h.scale_pos i).le), l.cut_bot, l.cut_top, l.cut_inf, l.cut_sup,
    fun U => h.tendsto_len (l.rel_cut U)⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Transport

namespace OAI.NumberTheory.BSD.AC

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}

variable {q : (∀ i, (X i).Cut) → x.Cut}

theorem lawLim_iff : LawLim u X x q ↔ Degree.LawLim u 1 (fun i => (X i).D) x.D q := by
  simp only [LawLim, Degree.LawLim, Pi.one_apply, Law.amp, Real.toNNReal_one, one_smul]

namespace LawLim

variable (h : LawLim u X x q)
include h

theorem law : Tendsto (fun i => (X i).law) u (𝓝 x.law) := by
  simpa only [Penalty.zero_push, Degree.penalize_zero] using! h 0

theorem top : Tendsto (fun i => (X i).D.d ⊤) u (𝓝 (x.D.d ⊤)) := by
  rw [← x.closed_D.mean_law]
  exact h.law.law_mean.congr (fun i => (X i).closed_D.mean_law)

theorem pressure (t : ℝ) (p : Penalty (∀ i, (X i).Cut)) :
    Tendsto (fun i => (X i).D.pressure t (p.push (· i))) u (𝓝 (x.D.pressure t (p.push q))) := by
  rw [Degree.pressure, ← (x.closed_D.penalize _).call_law]
  exact ((h p).law_call _).congr (fun i => congrFun ((X i).closed_D.penalize _).call_law _)

theorem weakLim (hr : RankCompat u 1 q) :
    Degree.WeakLim u 1 (fun i => (X i).D) x.D q where
  toRankCompat := hr
  closed := x.closed_D
  tendsto_top := by simpa only [Pi.one_apply, one_mul] using h.top
  pressure t p := by simpa only [Pi.one_apply, one_mul] using h.pressure t p

end LawLim

namespace Transport.Link

variable [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B}
variable (l : P.Link X x)

theorem weakLim : Degree.WeakLim u 1 (fun i => (X i).D) x.D l.fiber.cut :=
  l.prices.law.weakLim (P.limit.rankCompat l.fiber)

theorem tendsto_pressure (t : ℝ) (p : Penalty (∀ i, (X i).Cut)) :
    Tendsto (fun i => (X i).D.pressure t (p.push (· i))) u
      (𝓝 (x.D.pressure t (p.push l.fiber.cut))) :=
  l.prices.law.pressure t p

variable {U : ∀ i, (X i).Cut} {u₀ : x.Cut}

theorem recover_iff_recovers (hall : ∀ i, (X i).Good (U i)) (hu : l.fiber.relCut U u₀) :
    l.Recover U u₀ ↔ Degree.Recovers u 1 (fun i => (X i).D) x.D U u₀ :=
  ⟨fun h => ⟨.of_forall hall, h.good, by simpa only [Pi.one_apply, one_mul] using! h.tendsto⟩,
    fun h => ⟨hall, hu, h.reg, by simpa only [Pi.one_apply, one_mul] using! h.tendsto⟩⟩

theorem Recover.recovers {l : P.Link X x} (h : l.Recover U u₀) :
    Degree.Recovers u 1 (fun i => (X i).D) x.D U u₀ :=
  (l.recover_iff_recovers h.all h.rel).mp h

theorem Recover.recovers_cut {l : P.Link X x} (h : l.Recover U u₀) :
    Degree.Recovers u 1 (fun i => (X i).D) x.D U (l.fiber.cut U) :=
  by rw [h.rel.eq]; exact h.recovers

theorem upperLim : Degree.UpperLim u 1 (fun i => (X i).D) x.D l.fiber.cut where
  toRankCompat := P.limit.rankCompat l.fiber
  upper {U t} h := by
    rw [Degree.coe_le_extd]
    exact l.upper U t fun s hs => by simpa only [Pi.one_apply, one_mul] using! h s hs

theorem relax [P.IsOnto] :
    (l.fiber.rLim P.ultra).Relax (fun i => (X i).D) x.D where
  closed := x.closed_D
  rec_top := l.weakLim.rec_top
  upper := l.upperLim.upper
  recover h := by
    obtain ⟨U,g⟩ := l.lift_recover h
    exact ⟨U, g.rel, g.recovers_cut⟩

end Transport.Link
end OAI.NumberTheory.BSD.AC
