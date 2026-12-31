module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Sampling an arc in a hull

Suppose we have a `K`-parameter family of profiles, in a stable
space, whose values at each point trace arcs. Then **every Taylor
coefficient** is in the same space. This is by linear approximation
on price boxes, via arc interpolation. The closed hull concept is
convenient in that we don't need any price estimates in this criterion,
or any liftability hypothesis for the joint family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull

set_option autoImplicit false

public section

open ZoomCalc Filter

variable [Zoom] [HullTheory]
variable {β X R : Type}
variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]

/-- For the local boundedness needed here, we just use continuity of
multiplication on profiles. -/
private theorem box_bound {g : β → X → KC} (hg : Good g)
    (B : Finset β) (q : ℝ) :
    ∃ p, ∀ b ∈ B, ∀ x, Price q x → Price p (g b x) := by
  let c (n : ℝ) : β → X → KC := fun _ _ => ↑(mon n)
  have h : LocLimAt atTop c 0 := by
    intro b p _
    refine (eventually_ge_atTop p).mono fun n hn _ _ => ?_
    rw [Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact ((Price.mon _).mono hn).ofK
  have h' := (normal_mul hg).map_lim h
    (fun n _ => LiftsOn.const (mon n : KC)) stable_good.zero
  rw [mul_zero] at h'
  obtain ⟨n, hn⟩ := ((eventually_all_finset B).mpr (fun b _ => h' b 0 q)).exists
  refine ⟨-n, fun b hb x hx => ?_⟩
  have hu := hn b hb x hx
  change Price 0 (g b x * (mon n : KC) - 0) at hu
  rw [sub_zero] at hu
  have hc := (ExactPrice.mon n).ofK
  simpa only [zero_add, mul_inv_cancel_right₀ hc.ne_zero] using hu.mul hc.inv.price

variable [ArcTheory]
variable {P : (β → X → KC) → Prop} {F : K → β → X → KC}

theorem Stable.arc_coeffZ (hp : Stable P)
    (hf : ∀ t ∈ delta, P (F t))
    (ha : ∀ b x, Arc (fun t => F t b x))
    (m : ℕ) :
    P (fun b x => coeffZ (fun t => F t b x) m) := by
  apply hp.approx
  intro B p q
  let f (z : {b // b ∈ B} × {x // Price q x}) (t : K) : KC := F t z.1.val z.2.val
  have bound : ∀ t ∈ delta, ∃ r, ∀ z, Price r (f z t) := by
    intro t ht
    obtain ⟨r, hr⟩ := box_bound (hp.good (hf t ht)) B q
    exact ⟨r, fun z => hr _ z.1.property _ z.2.property⟩
  obtain ⟨n,u,c,hu,_,he⟩ :=
    arc_interp_coeffZ (f := f) (fun _ => ha _ _) bound zero_lt_one p m
  refine ⟨∑ j, c j • F (u j), hp.sum (fun j _ => ?_), ?_⟩
  · rw [← algebraMap_smul KC]
    exact hp.smul _ (hf _ (mem_delta.mpr ((hu j).high zero_lt_one)))
  · intro b hb x hx
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact (he (⟨b,hb⟩,⟨x,hx⟩)).sub_symm

theorem Stable.arc_difZ (hp : Stable P)
    (hf : ∀ t ∈ delta, P (F t))
    (ha : ∀ b x, Arc (fun t => F t b x)) :
    P (fun b x => difZ (fun t => F t b x) 0 1) := by
  simpa only [coeffZ_one] using hp.arc_coeffZ hf ha 1

theorem Stable.hol_difZ {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {F : A → β → X → KC} {r : ℝ} {a : A}
    (hp : Stable P)
    (hf : ∀ t ∈ disc r a, P (F t))
    (ha : ∀ b x, Hol (fun t => F t b x) (disc r a))
    (v : A) :
    P (fun b x => difZ (fun t => F t b x) a v) := by
  obtain ⟨q, hv⟩ := exists_price v
  let c := mon (r-q)
  have hs : Price r (c • v) := by
    simpa only [sub_add_cancel] using (Price.mon (r-q)).smul hv
  have h := hp.arc_difZ (F := fun t => F (a + t • (c • v)))
    (fun _ ht => hf _ (mapsTo_line_disc a hs ht))
    (fun b x => (ha b x).line hs)
  replace h := hp.smul (algebraMap K KC c⁻¹) h
  rw [algebraMap_smul] at h
  refine (congrArg P (funext fun b => funext fun x => ?_)).mp h
  have hl : HolAt (fun t => F t b x) a := ⟨r, ha b x⟩
  rw [Pi.smul_apply, Pi.smul_apply, difZ_line (f := fun t => F t b x),
    hl.difZ_dir_smul, inv_smul_smul₀ (mon_pos _).ne']

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull
