module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Product
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Compare
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.VarE
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Compare
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.IntervalCall
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Variance
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.SlopeVariance
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Probe

/-!
# Transfer moments

At a probe which is an integral probe `x` times a scalar `c`, read the
degree and variance on a regular interval in the section chart using
the (unscaled) slope law on the interval for `delta`.

First, the chart law at the integral probe is based on a possibly
smaller regular domain; but it has the same calls, hence the same slope
law. Relative upper semicontinuity suffices to identify the energy
variance with the slope variance. Finally scale the probe.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open OAI.NumberTheory.HeckeWeil.AR Energy

/-- Read moment data on an interval by scaling. -/
structure Readout {L : Type*} [RankLat L] (D : Deg L ℝ) (X Y : L) (c : ℝ) (a : SLaw) : Prop where
  mass : a.mass = len Y - len X
  degree : D.deg Y - D.deg X = c^2 * a.moment
  variance [Fact (X ≤ Y)] : (D.interval X Y).variance = (((c^2)^2 : ℝ) : EReal) * a.VarE

section

variable {L : Type*} [RankLat L]

private lemma relative_subset {D d : Deg L ℝ}
    (full : D.Full)
    (sub : ∀ x, d.Reg x → D.Reg x ∧ d.deg x = D.deg x)
    (bot : d.Reg ⊥)
    (sup : ∀ x y, d.Reg x → d.Reg y → d.Reg (x ⊔ y))
    (inf : ∀ x y, d.Reg x → d.Reg y → d.Reg (x ⊓ y)) :
    d.RelativeLaw where
  nonempty := ⟨_,bot⟩
  bdd := full.bdd.imp fun _ h x hx ↦ (sub x hx).2.trans_le (h (sub x hx).1)
  host := ⟨⊤,fun _ _ ↦ le_top⟩
  sup := sup _ _
  inf := inf _ _
  supermod hx hy := by
    rw [(sub _ hx).2, (sub _ hy).2, (sub _ (inf _ _ hx hy)).2, (sub _ (sup _ _ hx hy)).2]
    exact full.supermod (sub _ hx).1 (sub _ hy).1
  usc x hx _ hc := by
    have hh := full.relativeLaw.usc.mono
      (t := {x | d.Reg x}) (fun x hx ↦ (sub x hx).1) x hx
    filter_upwards [hh _ ((sub _ hx).2.symm.trans_lt hc), self_mem_nhdsWithin] with y hy hry
    exact (sub _ hry).2.trans_lt hy

private lemma readout_aux {D d : Deg L ℝ} {X Y : L} [Fact (X ≤ Y)] {c : ℝ}
    (hx : d.Reg X) (hy : d.Reg Y)
    (h : (d.interval X Y).RelativeLaw)
    (e : D.interval X Y = c^2 • d.interval X Y) :
    Readout D X Y c (d.interval X Y).slope := by
  have b : (d.interval X Y).EBase :=
    { bot := hx
      top := hy
      deg_bot := sub_self _
      sup := h.sup
      inf := h.inf
      supermod := h.supermod }
  have m := h.slope_data b.bot b.deg_bot b.top (fun _ _ ↦ le_top)
  refine ⟨m.2.2.1, ?_, ?_⟩
  · change (D.interval X Y).deg ⊤ = _
    rw [e, m.2.2.2]; rfl
  · intro
    rw [e, b.variance_smul (sq_nonneg c), h.variance_eq b]

end

namespace Grid
open C11EC Sheet Set

variable {C : Sheet} [C.Linear KB] [C.Length]
  {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I]
  (g : Grid V I Λ) (A : Atlas I Λ)

/-- Continuity of chart degree as a function of the probe. -/
lemma continuous_test_deg (X : Iic V.full) :
    Continuous fun x ↦ ((g.dLat A).test ((1 : Beta).sq x)).deg X := by
  change Continuous fun x ↦ ((1 : Beta).sq x).dot ((g.dLat A).deg X)
  simp_rw [Beta.sq_dot, Form.quad, Form.bilin_eq, SymMat.ev_eq]
  fun_prop

variable [C.Complete] [Fintype Λ] [C.Ab] [Clamp] [CodeFacts] [DeltaQuad] [DeltaCalls]

lemma readout {X Y} (le : X ≤ Y)
    (hx : (g.dLat A).Reg X) (hy : (g.dLat A).Reg Y)
    (x : I → ℤ) (c : ℝ) :
    Readout ((g.dLat A).test ((1 : Beta).sq (c • (fun i ↦ (x i : ℝ))))) X Y c
      ((g.delta A x).interval X.val Y.val).slope := by
  have : Fact (X ≤ Y) := ⟨le⟩
  let d := (g.dLat A).test ((1 : Beta).sq (fun i ↦ (x i : ℝ)))
  have eq : (d.interval X Y).slope = ((g.delta A x).interval X.val Y.val).slope :=
    Deg.slope_congr (congrFun ((g.H_dLat ..).trans (g.interval_eq_delta A x le hx hy)))
  rw [← eq]
  refine readout_aux hx hy ?_ ?_
  · have k z := g.delta_fullOn A z
    have good : ((g.delta A x).comap (Subtype.val : Iic V.full → C.Cut)).Good :=
      (k x).toGood.comap _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) continuous_subtype_val
    refine relative_subset (good.full_interval (hx x) (hy x)) ?_ hx
      (fun _ _ h h' z ↦ (k z).sup (h z) (h' z)) (fun _ _ h h' z ↦ (k z).inf (h z) (h' z))
    intro Z h
    exact ⟨h x, congrArg₂ (· - ·) (g.deg_eq_delta A x h) (g.deg_eq_delta A x hx)⟩
  · rw [show (1 : Beta).sq (c • (fun i ↦ (x i : ℝ))) = c^2 • (1 : Beta).sq (fun i ↦ (x i : ℝ))
      from Form.sq_smul (v := Beta.dims 1 I) c () _]
    ext Z
    · rfl
    let p := (1 : Beta).sq (fun i ↦ (x i : ℝ))
    change (c^2 • p).dot _ - (c^2 • p).dot _ = c^2 • (p.dot _ - p.dot _)
    rw [map_smul, smul_sub]; rfl

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
