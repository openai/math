module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivativeMatrix
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Depth
public import Mathlib.RingTheory.Nilpotent.Defs
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.NilRemove
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Vertical

/-!
# Removal with wheel equations

Many-variable nilpotent residue removal, by slicing with diagonals.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open AG
variable {X I n : Type} [TopologicalSpace X] [Plots X] [Fintype I] [DecidableEq I]
    [Fintype n] [DecidableEq n] {x : X} {z : X → I → ℂ}

structure WheelEq (z : X → I → ℂ) (b : Finset I) (A B : I → X → Matrix n n ℂ)
    (f : X → Matrix n n ℂ) (y : X) : Prop where
  hol : HolAt f y
  eqn (i) : wheel z b i f y = f y * A i y - A i y * f y + B i y

variable {b : Finset I} {A B : I → X → Matrix n n ℂ} {f : X → Matrix n n ℂ}

private lemma slice {c : ℂ → X} (hc : HolAt c 0)
    (e : z ∘ c =ᶠ[𝓝 (0:ℂ)] fun t => z (c 0) + t • (1 : I → ℂ))
    (hz : HolIsoAt z (c 0))
    (a : ∀ i, ContinuousAt (A i) (c 0)) (p : ∀ i, ContinuousAt (B i) (c 0))
    (nil : ∀ v : I → ℂ, (∀ i, v i ≠ 0 → spoke b i (z (c 0)) = 0) →
      IsNilpotent (∑ i, v i • A i (c 0)))
    (h : ∀ᶠ y in 𝓝 (c 0), z y ∈ away b → WheelEq z b A B f y) :
    ∃ g, AnalyticAt ℂ g 0 ∧ g =ᶠ[𝓝[≠] (0:ℂ)] (f ∘ c) := by
  classical
  let v i (t : ℂ) := if spoke b i (z (c 0)) = 0 then 1 else t / spoke b i (z (c t))
  have vc i : ContinuousAt (v i) 0 := by
    unfold v; split_ifs with hi
    · exact continuousAt_const
    · exact continuousAt_id.div ((spoke_hol hz b i).comp hc).continuousAt hi
  refine nil_remove
    (A := fun t => ∑ i, v i t • A i (c t)) (B := fun t => ∑ i, v i t • B i (c t))
    (tendsto_finsetSum _ fun i _ => (vc i).smul ((a i).comp hc.continuousAt))
    (tendsto_finsetSum _ fun i _ => (vc i).smul ((p i).comp hc.continuousAt))
    (nil (fun i => v i 0) (fun i hi => by contrapose! hi; simp [v,hi])) ?_
  have q := (hc.continuousAt.eventually (h.and hz.eventually)).and
    (hc.eventually.and e.eventuallyEq_nhds)
  filter_upwards [q.filter_mono nhdsWithin_le_nhds,
    (diag_tendsto b (z (c 0))).eventually eventually_mem_nhdsWithin] with t ht haw
  obtain ⟨⟨he,iz⟩,hc',et⟩ := ht
  have ez := et.self_of_nhds
  simp only [Function.comp_apply] at ez
  rw [← ez] at haw
  have w := he haw
  refine ⟨holAt_iff.mp (w.hol.comp hc'),?_⟩
  have der : HasDerivAt (z ∘ c) 1 t := by
    simpa using ((((hasDerivAt_id' t).smul_const (1 : I → ℂ)).const_add
      (z (c 0))).congr_of_eventuallyEq et)
  change _ • deriv (fun t => f (c t)) t = _
  erw [(along' iz hc' der w.hol).deriv,chart_sum,Finset.smul_sum,
      Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m : v i t * spoke b i (z (c t)) = t := by
    unfold v; split_ifs with hi
    · rw [ez]
      simp only [spoke] at hi ⊢
      split_ifs at *
      · simp [hi]
      · exact (one_ne_zero hi).elim
    · exact div_mul_cancel₀ _ (by unfold spoke; split_ifs with h; exact haw _ h; exact one_ne_zero)
  rw [Function.comp_apply,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,← smul_add,
      ← w.eqn,wheel,← mul_smul (v i t),m]
  simp

lemma wheel_remove (hz : HolIsoAt z x)
    (a : ∀ i, HolAt (A i) x) (p : ∀ i, HolAt (B i) x)
    (nil : ∀ᶠ y in 𝓝 x, ∀ v : I → ℂ, (∀ i, v i ≠ 0 → spoke b i (z y) = 0) →
      IsNilpotent (∑ i, v i • A i y))
    (h : ∀ᶠ y in 𝓝 x, z y ∈ away b → WheelEq z b A B f y) :
    ∃ g, HolAt g x ∧ ∀ᶠ y in 𝓝 x, z y ∈ away b → g y = f y := by
  let l := localInv z x
  have t := tendsto_localInv hz
  have r := localInv_right hz
  have hl := (holIsoAt_localInv hz).holAt.eventually
  have an : ∀ᶠ w in 𝓝 (z x), w ∈ away b → AnalyticAt ℂ (f ∘ l) w := by
    filter_upwards [hl,t.eventually h,r] with w hw he eq haw
    exact holAt_iff.mp ((he ((show z (l w) = w from eq).symm ▸ haw)).hol.comp hw)
  have e := (diag_tendsto b (z x)).eventually (eventually_nhdsWithin_iff.mpr an)
  refine (vertical_remove 1 e ?_).elim fun g hg => ?_
  swap
  · refine ⟨_,(holAt_iff.mpr hg.1).comp hz.holAt,?_⟩
    filter_upwards [hz.holAt.continuousAt.eventually an,localInv_left hz] with y hy eq mem
    exact (hg.2 _ (hy mem).continuousAt).trans (congrArg f eq)
  · have va := eventually_all.mpr fun i => (a i).eventually
    have vp := eventually_all.mpr fun i => (p i).eventually
    filter_upwards [hl,r.eventuallyEq_nhds,t.eventually
      (hz.eventually.and (va.and (vp.and (nil.and h.eventually_nhds))))] with w hw eq k
    let d (s : ℂ) := w + s • (1 : I → ℂ)
    have hd : HolAt d 0 := holAt_iff.mpr (by unfold d; fun_prop)
    have dz : d 0 = w := by simp [d]
    rw [← dz] at hw eq k
    obtain ⟨iso,ca,cp,n,h⟩ := k
    refine slice (hw.comp hd) ?_ iso (fun i => (ca i).continuousAt)
      (fun i => (cp i).continuousAt) n h
    apply (eq.comp_tendsto hd.continuousAt).trans
    have q : z ((l ∘ d) 0) = w := eq.self_of_nhds.trans dz
    exact .of_forall fun s => (congrArg (· + s • (1 : I → ℂ)) q).symm

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
