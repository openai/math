module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.TubeDiv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeProbes
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TestIntegral

/-!
# Stokes for jets

Each `d : Drum` has a fixed domain (`d.zone`). The formula `Drum.Time.stokes`
applies at any prefix `t : d.Time`: the integral of `J.div` is expressed as
the terminal slice term minus the initial slice term plus the inner and
outer wall fluxes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set SmoothBranching.Ultra MeasureTheory Filter Tube
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

@[expose] public section

namespace Drum.Time

variable {d : Drum}

def innerWall (t : d.Time) : Test d.zone where
  m := d.tube.innerWall t.val
  finite := by intro; infer_instance
  lives := t.good.ae_innerWall.mono fun _ h => t.dom_sub h.1

def outerWall (t : d.Time) : Test d.zone where
  m := d.tube.outerWall t.val
  finite := by intro; infer_instance
  lives := t.good.ae_outerWall.mono fun _ h => t.dom_sub h.1

lemma innerWall_mem (t : d.Time) : ∀ᶠ p in t.innerWall.probes,
    Ev (p.x.val ∈ d.tube.dom t.val ∧ x p.x.val = d.tube.a) :=
  t.innerWall.of_ae (P := fun z => z ∈ _ ∧ x z = _) (.of_forall t.good.ae_innerWall)

lemma outerWall_mem (t : d.Time) : ∀ᶠ p in t.outerWall.probes,
    Ev (p.x.val ∈ d.tube.dom t.val ∧ x p.x.val = d.tube.b (p.x.val 0)) :=
  t.outerWall.of_ae (P := fun z => z ∈ _ ∧ x z = _) (.of_forall t.good.ae_outerWall)

end Drum.Time

namespace Jet

variable {d : Drum}

lemma smooth_pair : ContDiff ℝ ∞ (fun p : V 4 × V 4 => p.1 ⬝ᵥ p.2) :=
  ContDiff.sum (s := Finset.univ) (f := fun i (p : V 4 × V 4) => p.1 i * p.2 i) fun i _ =>
    ((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul ((contDiff_apply ℝ ℝ i).comp contDiff_snd)

def innerFlux (J : Jet d.zone (V 4)) : Jet d.zone ℝ :=
  let N := Jet.of d.zone Tube.innerN fun z => contDiffAt_innerN (d.good.x_lt z.2)
  (N.pair J).post (fun p => p.1 ⬝ᵥ p.2) fun _ => smooth_pair.contDiffAt

def outerFlux (J : Jet d.zone (V 4)) : Jet d.zone ℝ :=
  let N := Jet.of d.zone Tube.outerN fun z => contDiffAt_outerN (d.good.x_lt z.2)
  (N.pair J).post (fun p => p.1 ⬝ᵥ p.2) fun _ => smooth_pair.contDiffAt

lemma run_innerFlux [UIdx] (J : Jet d.zone (V 4)) (z : d.zone.Loc) :
    J.innerFlux z = innerN z.val ⬝ᵥ J z := rfl

lemma run_outerFlux [UIdx] (J : Jet d.zone (V 4)) (z : d.zone.Loc) :
    J.outerFlux z = outerN z.val ⬝ᵥ J z := rfl

end Jet

end

namespace Drum.Time

variable {d : Drum}

private lemma asInt [UIdx] {z : Zone} (μ : Test z) (f : Jet z ℝ) (g : V 4 → ℝ)
    (h : ∀ p : z.Loc, f p = g p.val) :
    μ.total f = ∫ w, g w ∂μ.m :=
  integral_congr_ae (μ.lives.mono fun w hw =>
    (f.out_val ⟨w,hw⟩).trans (h _))

public lemma stokes (t : d.Time) (J : Jet d.zone (V 4)) [UIdx] :
    t.bulk.total J.div =
      t.slice.total (J.get 0) - (0 : d.Time).slice.total (J.get 0) +
      t.innerWall.total J.innerFlux + t.outerWall.total J.outerFlux := by
  have hJ w (hw : w ∈ d.tube.dom t.val) : ContDiffAt ℝ 1 J.rep w :=
    (J.cd ⟨w,t.dom_sub hw⟩).of_le (by simp)
  have sl (s : d.Time) := asInt s.slice (J.get 0) (fun w => J.rep w 0)
    (fun p => congrFun (J.rep_val p).symm 0)
  rw [asInt _ _ (fun w => ∑ i, pd i J.rep w i) (J.run_div_rep), sl, sl,
    asInt t.innerWall _ (fun w => innerN w ⬝ᵥ J.rep w) (fun p => by rw [J.rep_val]; rfl),
    asInt t.outerWall _ (fun w => outerN w ⬝ᵥ J.rep w) (fun p => by rw [J.rep_val]; rfl)]
  exact t.good.stokes hJ

end Drum.Time

/-! ## One-sided vanishing -/

@[expose] public section

/-- The (signed) quantity `v` is asymptotically nonnegative at scale `r`; and
if its opposite is too, we get conclusion `P`. To get all desired conclusions
it suffices to show the sum is asymptotically nonpositive. -/
def Deposit (r v : Hy ℝ) (P : Prop) : Prop :=
  Lower v r ∧ (Lower (-v) r → P)

variable {r v w : Hy ℝ} {P Q : Prop}

lemma Deposit.add (a : Deposit r v P) (b : Deposit r w Q) :
    Deposit r (v+w) (P ∧ Q) := by
  refine ⟨a.1.add b.1, fun h => ⟨a.2 ?_, b.2 ?_⟩⟩
  · exact (b.1.add h).congr (.of_forall (by intro; dsimp only; abel))
  · exact (a.1.add h).congr (.of_forall (by intro; dsimp only; abel))

lemma Deposit.finish (a : Deposit r v P) (hv : Ev (v ≤ 0)) : P :=
  a.2 (.of_nonneg (hv.mono fun h => neg_nonneg.mpr h))

variable {z : Zone}

lemma Test.deposit (μ : Test z) (f : Jet z ℝ)
    (h : ∀ᶠ p in μ.probes, Lower (f p.x) (r*p.A^2)) :
    Deposit r (μ.total f) (∀ᶠ p in μ.probes, f p.x ≺₀ r*p.A^2) :=
  ⟨μ.total_lower f h, μ.vanish f h⟩

lemma Test.deposit_neg (μ : Test z) (f : Jet z ℝ)
    (h : ∀ᶠ p in μ.probes, Lower (-(f p.x)) (r*p.A^2)) :
    Deposit r (-μ.total f) (∀ᶠ p in μ.probes, f p.x ≺₀ r*p.A^2) := by
  have a := μ.deposit (-f) h
  refine ⟨a.1.congr (.of_forall (μ.total_neg f)), fun h' => ?_⟩
  have ht : Lower (-μ.total (-f)) r :=
    h'.congr (.of_forall (congrArg Neg.neg (μ.total_neg f).symm))
  exact (a.2 ht).mono fun p hp => (neg_same _).2.trans_little hp

/-- Probe form for currents with one-sided estimates. The asymptotic signs
are nonpositive for divergence and the initial time component, nonnegative
for the terminal component and the two wall fluxes. -/
lemma Drum.Time.stokes_vanish {d : Drum} (t : d.Time) (J : Jet d.zone (V 4))
    (hd : ∀ᶠ p in t.bulk.probes, Lower (-(J.div p.x)) (r*p.A^2))
    (ht : ∀ᶠ p in t.slice.probes, Lower (J p.x 0) (r*p.A^2))
    (hz : ∀ᶠ p in (0 : d.Time).slice.probes, Lower (-(J p.x 0)) (r*p.A^2))
    (hi : ∀ᶠ p in t.innerWall.probes, Lower (J.innerFlux p.x) (r*p.A^2))
    (ho : ∀ᶠ p in t.outerWall.probes, Lower (J.outerFlux p.x) (r*p.A^2)) :
    (∀ᶠ p in t.bulk.probes, J.div p.x ≺₀ r*p.A^2) ∧
    (∀ᶠ p in t.slice.probes, J p.x 0 ≺₀ r*p.A^2) ∧
    (∀ᶠ p in (0 : d.Time).slice.probes, J p.x 0 ≺₀ r*p.A^2) ∧
    (∀ᶠ p in t.innerWall.probes, J.innerFlux p.x ≺₀ r*p.A^2) ∧
    (∀ᶠ p in t.outerWall.probes, J.outerFlux p.x ≺₀ r*p.A^2) := by
  have d₀ := t.bulk.deposit_neg J.div hd
  have t₀ := t.slice.deposit (J.get 0) ht
  have z₀ := (0 : d.Time).slice.deposit_neg (J.get 0) hz
  have i₀ := t.innerWall.deposit J.innerFlux hi
  have o₀ := t.outerWall.deposit J.outerFlux ho
  refine (d₀.add (t₀.add (z₀.add (i₀.add o₀)))).finish (.of_forall ?_)
  intro
  rw [t.stokes J, sub_eq_add_neg, add_assoc, add_assoc, neg_add_cancel]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
