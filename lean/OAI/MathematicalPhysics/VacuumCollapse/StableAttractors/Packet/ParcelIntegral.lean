module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling

-- internal

/-!
# Time integration

Duhamel-time integration preserves rolling profiles (`Roll.integral_apply`).
After changing variables, integrate rolling over a fixed interval,
commuting integration with all derivatives (including of the envelope)
and with discrete Fourier analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology
open scoped Est

open Ep (K H)

variable [Epoch] [Ladder]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {p : ℋ Parcel} {s t c D : ℋ ℝ}

-- begin internal

open Gauge PO Net

omit [Epoch] [Ladder] [CompleteSpace F] in
private theorem dust_integral {f : ℋ (ℝ → F)}
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc 0 1) → Dust (f r) D) :
    Dust (∫ r in (0 : ℝ)..1, f r) D := by
  intro b
  simpa only [sub_zero, one_mul] using Dom.intervalIntegral (fun r hr => h r hr b)

private theorem packed_integral {f : ℋ (X 3 → ℝ → F)} (hp : Shape p)
    (hu : ∀ y : ℋ (X 3), Ev (y ∈ p.box) → ∀ r : ℋ ℝ, Ev (r ∈ uIcc 0 1) →
      UCAt ⊤ (Function.uncurry f) (y, r))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc 0 1) → Packed p (fun y => f y r) D) :
    Packed p (fun y => ∫ r in (0 : ℝ)..1, f y r) D := by
  constructor
  · intro y hy
    have hh := (sym_cis (hp.phase_drift y).neg).uc
    unfold Parcel.peel
    simp only [← intervalIntegral.integral_smul]
    refine (sym_intervalIntegral (f := fun y r => cis (-p.phase y) • f y r)
      (fun r hr => ?_) (fun r hr => (h r hr).env y hy)).mono (by dust [])
    exact (hh.comp (x := (y, r)) (f := Prod.fst) (fun _ _ => Ev.all contDiffAt_fst)).bilinear
      (hu y hy r hr) (ContinuousLinearMap.lsmul ℝ ℂ)
  · exact fun y hy ht => dust_integral fun r hr => (h r hr).tail y hy ht
  · intro k hk ht
    refine (dust_integral (f := fun r => p.hear (fun y => f y r) k)
      (fun r hr => (h r hr).narrow k hk ht)).congr ?_
    have hh : Ev (∀ y, ContinuousOn (fun r => p.cut y • f y r) (uIcc 0 1)) := by
      refine Ev.forall_iff.mpr fun y => ?_
      by_cases hy : Ev (y ∈ p.box)
      · unfold ContinuousOn
        refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
        evt [(hu y hy r hr).continuous] with hc
        exact (continuousAt_const.smul
          (hc.comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
      · evt [hp.cut_off, hp.cage_box, Ev.not_iff.mpr hy] with ho hs hy
        simp only [(ho _ (fun h => hy (interior_subset (hs h)))).eq_of_nhds,
          Pi.zero_apply, zero_smul]
        exact continuousOn_const
    evt [hh]
    unfold Parcel.hear ft Parcel.sealAt
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_smul]
    · exact fun _ _ => (continuousOn_const.smul (hh _)).intervalIntegrable

private theorem roll_integral {f : ℋ (X 4 → ℝ → F)} (hp : Shape p)
    (hu : ∀ y : ℋ (X 3), Ev (y ∈ p.box) → ∀ r : ℋ ℝ, Ev (r ∈ uIcc 0 1) →
      UCAt ⊤ (Function.uncurry f) (X.cons t y, r))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc 0 1) → Roll p (fun z => f z r) t c D) :
    Roll p (fun z => ∫ r in (0 : ℝ)..1, f z r) t c D := by
  have reg (y : ℋ (X 3)) (hy : Ev (y ∈ p.box)) (n : ℕ) :
      Ev (∀ r ∈ uIcc 0 1, CAt n (Function.uncurry f) (X.cons t y, r)) :=
    Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => hu y hy r hr n le_top
  refine ⟨fun y hy n _ => (reg y hy n).mono fun h => cAt_intervalIntegral h, fun j => ?_⟩
  let w := List.replicate j (0 : Fin 4)
  let v : ℋ (X 3 → ℝ → F) := fun y r => pds w (fun z => f z r) (X.cons t y)
  refine (packed_integral (f := v) hp ?_ (fun r hr => (h r hr).tower j)).local_congr hp ?_
  · intro y hy r hr
    let g : ℋ (X 3 × ℝ → X 4 × ℝ) := fun z => (X.cons t z.1, z.2)
    have hg : UCAt ⊤ g (y, r) := by intro n _; evt []; unfold g; est
    have hf := hu y hy r hr
    refine ((hf.pds (w.map Sum.inl) le_top).comp (x := (y, r)) (f := g) hg).congr ?_
    evt [hf w.length le_top, hg.continuous] with hf hg
    filter_upwards [hg.eventually hf.ev_nat] with z hz using pds_left w hz
  · intro y hy
    evt [reg y hy w.length] with hf
    have hs : ∀ᶠ z in 𝓝 (X.cons t y), ∀ r ∈ uIcc 0 1, CAt w.length (Function.uncurry f) (z, r) :=
      isCompact_uIcc.eventually_forall_of_forall_eventually fun r hr => (hf r hr).ev_nat
    filter_upwards [(near_space t y).eventually hs] with _ hy using pds_intervalIntegral hy w le_rfl

-- end internal

/-- Duhamel integration with a smooth linear propagator. -/
theorem Roll.integral_apply
    (hp : Shape p) (hc : K.Lo 0 c) (hlen : K.Bd 0 (t - s))
    {f : ℋ (X 4 → E)} {L : ℋ (ℝ × ℝ → E →L[ℂ] F)}
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∃ A B : ℋ ℝ,
      Roll p f r c A ∧ K.g.Sym ⊤ L (r, t) (fun _ => c) B ∧ K.g.Dom (A * B) D) :
    Roll p (fun x => ∫ r in s..x 0, L (r, x 0) (f (X.cons r (X.tail x)))) t c D := /-impl-/ by
  let m : ℋ (ℝ → ℝ → ℝ) := fun r v => r*v + (1-r)*s
  let g : ℋ (X 4 → ℝ → F) := fun z r =>
    L (m r (z 0), z 0) (f (X.cons (m r (z 0)) (X.tail z)))
  have hi : K.g.Drift ⊤ (fun v => v) t (fun _ => c) c⁻¹ :=
    Drift.coord_self () (by dust [hc])
  have hm (r : ℋ ℝ) (hr : Ev (r ∈ uIcc 0 1)) : Ev (m r t ∈ uIcc s t) := by
    evt [hr]
    rw [uIcc_of_le zero_le_one] at hr
    exact (convex_Icc _ _)
      (right_mem_uIcc : t ∈ uIcc s t) left_mem_uIcc hr.1 (sub_nonneg.mpr hr.2) (add_sub_cancel _ _)
  have hv : Roll p (fun z => ∫ r in (0 : ℝ)..1, g z r) t c D := by
    refine roll_integral hp (fun y hy r hr => ?_) (fun r hr => ?_)
    · obtain ⟨A, B, hf, hL, _⟩ := h _ (hm r hr)
      let x : ℋ (X 4 × ℝ) := (X.cons t y, r)
      refine (hL.uc.comp (x := x) (f := fun z => (m z.2 (z.1 0), z.1 0)) ?_).bilinear
        ((hf.loc y hy).comp (x := x)
         (f := fun z => X.cons (m z.2 (z.1 0)) (X.tail z.1)) ?_) appR
      all_goals intro n _; evt []; unfold m; est
    · obtain ⟨A, B, hf, hL, hAB⟩ := h _ (hm r hr)
      have rd : K.g.Dom r 1 := Dom.of_le (by
        evt [hr]; rw [uIcc_of_le zero_le_one] at hr
        simpa [abs_of_nonneg hr.1] using hr.2)
      have hfit : K.g.Fits ⊤ (fun v => (m r v, v)) t (fun _ => c) (fun _ => c) :=
        (((hi.smul_const rd).add (Drift.const _)).prodMk hi).fits (by intro i; dust [])
      exact ((hf.affine (a := r) (b := (1-r)*s) hp (by dust [rd])).clm hp
        (hL.comp (f := fun v => (m r v, v)) hfit)).mono (by dust [hAB])
  have hs : K.g.Sym ⊤ (fun v => v-s) t (fun _ => c) 1 :=
    ((hi.sub (Drift.const s)).mono (by dust [hc])).sym (by dust [hlen])
  refine ((hv.smul hp hs).mono (by dust [])).congr hp (Ev.all ?_)
  intro _ y _
  filter_upwards with x
  simp only [g, m, show ∀ (r v : ℝ), r*v + (1-r)*s = (v-s)*r+s from fun r v => by ring]
  simpa using intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun r => L (r, x 0) (f (X.cons r (X.tail x)))) (x 0 - s) s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
