module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyRegularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Linear existence for varying initial time

One fixed coefficient field; data given by restricting fixed functions to time slices.
Local existence with joint continuity in the initial time and the spacetime point.
Application: local gauge.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

-- begin internal

namespace Vary
variable {a b : ℝ} {n : ℕ} {I : Set ℝ}
variable {A : LinearEq ι} {d : ℝ → YData (ι → ℝ)}

def J (u : X 4 → ι → ℝ) := jet u (pd 0 u)

/-- Energy and embedding control the jet difference. -/
lemma diff (hab : a < b) (hn : 3 ≤ n) (ha : A.Valid .raw (Icc a b) n) :
    ∃ C : ℝ, ∀ {u v}, LSol n (Icc a b) A 0 u → LSol n (Icc a b) A 0 v →
      ∀ s ∈ Icc a b, ∀ x ∈ slab (Icc a b),
        ‖J u x - J v x‖ ≤ C * ynorm n (ydata u s - ydata v s) := by
  obtain ⟨C, _, h⟩ := ha.difference ℝ hab (by omega)
  let B := Torus.embedCost 3 0 (↑(n-1 : ℕ))
  let D := ‖YFld.jet (E := ι → ℝ) hn‖
  refine ⟨B * (D * C), fun {u v} hu hv s hs z => ?_⟩
  obtain ⟨t, x, rfl⟩ : ∃ t x, X.cons t x = z := ⟨_, _, X.cons_tail z⟩
  intro ht
  change t ∈ Icc a b at ht
  have pu := hu.path.has t ht
  have pv := hv.path.has t ht
  rw [mul_assoc, mul_assoc, J, J,
    ← jet_ydata ((hu.smooth (X.cons t x) ht).diff (by decide)),
    ← jet_ydata ((hv.smooth (X.cons t x) ht).diff (by decide)),
    ← Pi.sub_apply, ← pu.jet_sub pv hn]
  have hl : (3 : ℕ)/2 < (↑(n-1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num : ((3 : ℕ) : ℝ)/2 < ((2 : ℕ) : ℝ)) (Nat.cast_le.mpr (by omega))
  exact (((pu.sub pv).jet_bd hn).eval hl x).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h hu hv s hs t ht) (norm_nonneg _)) (Torus.embedCost_nonneg ..))

/-- Continuous dependence. For t near s, compare the t and s solutions
at time t: d(t) is close to the evolution of d(s) to t, by path continuity
of both d and the s solution. -/
lemma continuous (hab : a < b) (hn : 3 ≤ n) (ha : A.Valid .raw (Icc a b) n)
    (hd : YPath n (Icc a b) d) {w : ℝ → X 4 → ι → ℝ}
    (hw : ∀ t ∈ Icc a b, LSol n (Icc a b) A 0 (w t) ∧ ydata (w t) t = d t) :
    ContinuousOn (fun z : ℝ × X 4 => J (w z.1) z.2) (Icc a b ×ˢ slab (Icc a b)) := by
  obtain ⟨C, hC⟩ := diff hab hn ha
  intro ⟨s, x⟩ ⟨hs, hx⟩
  obtain ⟨hu, he⟩ := hw s hs
  let l := 𝓝[Icc a b ×ˢ slab (Icc a b)] (s, x)
  have lim : Tendsto (fun z => J (w z.1) z.2 - J (w s) z.2) l (𝓝 0) := by
    let F (t : ℝ) := C * ynorm n (d t - ydata (w s) t)
    have c : ContinuousOn F (Icc a b) := continuousOn_const.mul (hd.sub hu.path).ynorm
    have ht : Tendsto Prod.fst l (𝓝[Icc a b] s) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hz => hz.1)
    have e : F s = 0 := by simp [F, he]
    refine squeeze_zero_norm' (a := fun z => F z.1) ?_ (by rw [← e]; exact (c s hs).tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin] with z hz
    unfold F
    rw [← (hw _ hz.1).2]
    exact hC (hw _ hz.1).1 hu _ hz.1 _ hz.2
  have cj : CAt 1 (J (w s)) x := (hu.smooth x hx).jet ((hu.smooth x hx).pd _ le_rfl)
  have h : Tendsto (fun z => J (w s) z.2) l (𝓝 (J (w s) x)) :=
    cj.continuousAt.tendsto.comp continuous_snd.continuousWithinAt
  simpa [ContinuousWithinAt] using lim.add h

lemma wrappedPath {f : X 4 → ι → ℝ} {w : X 4 → X 4}
    (hw : ContDiff ℝ ↑(⊤ : ℕ∞) w) (hp : Torus.Per w)
    (hf : ∀ x, CAt n f (w x)) : HPath n I (slice (f ∘ w)) :=
  hPath_slice
    (fun x _ => (hf x).comp x (hw.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))
    (fun t _ => Wrap.slice_per (hp.comp f) t)

end Vary

-- end internal

/-- Local existence box for a linear homogeneous wave, with solution continuously
depending in first derivatives on initial time. -/
public theorem linear_family (n : ℕ) (hn : 16 ≤ n)
    {A : LinearEq ι} {d v : X 4 → ι → ℝ} {p : X 4}
    (ha : CAt n A p) (hg : ∀ᶠ x in 𝓝 p, (A x).p.Good)
    (hd : CAt n d p) (hv : CAt n v p) :
    ∃ D : Set (X 4), IsOpen D ∧ p ∈ D ∧
      ∃ I : Set ℝ, IsOpen I ∧ p 0 ∈ I ∧
        ∃ u : ℝ → X 4 → ι → ℝ,
          ContinuousOn (fun q : ℝ × X 4 => jet (u q.1) (pd 0 (u q.1)) q.2) (I ×ˢ D) ∧
          ∀ t ∈ I,
            COn (↑(n-5 : ℕ)) (u t) D ∧
            (∀ x ∈ D, pds [0, 0] (u t) x = (A x).acc (u t) x) ∧
            ∀ x ∈ D, x 0 = t → u t x = d x ∧ pd 0 (u t) x = v x := /-impl-/ by
  -- Periodize A, d, v by precomposition with a periodic clamp w.
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ha.ev_nat.and (hg.and (hd.ev_nat.and hv.ev_nat)))
  obtain ⟨q, hq, hqp⟩ := Wrap.wave (d := 4) (lt_min hr Real.pi_pos) (min_le_right ..)
  let w := Wrap.center q p
  have hm (x) := hr' (Metric.closedBall_subset_closedBall (min_le_left ..) (hq.c_mem p x))
  have wp := Wrap.center_per hqp p
  have wc := hq.c_smooth p

  -- Now solve on a fixed slab at order n.
  let a := p 0 - 1
  let b := p 0 + 1
  have hI : p 0 ∈ Ioo a b := ⟨sub_one_lt _, lt_add_one _⟩
  have hab := hI.1.trans hI.2
  have ac : COn n (A ∘ w) (slab (Icc a b)) :=
    fun x _ => (hm x).1.comp x (wc.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hA := LinearEq.valid_nat hab n
    (ac.lower (Nat.cast_le.mpr (by omega)))
    (fun t _ => Wrap.slice_per (wp.comp A) t) (fun x _ => (hm x).2.1)
  let f t := (slice (d ∘ w) t, slice (v ∘ w) t)
  have hf : YPath n (Icc a b) f := YPath.mk'
    (Vary.wrappedPath wc wp fun x => (hm x).2.2.1)
    ((Vary.wrappedPath wc wp fun x => (hm x).2.2.2).lower (Nat.sub_le ..))
  choose! u hu using fun t ht => hA.cauchy hab ht (by omega) (hf.has t ht) (f := 0) .zero

  -- Restrict where w acts as identity.
  obtain ⟨D, hD, ho, hp⟩ := mem_nhds_iff.mp
    ((hq.c_ev p).and
      ((continuous_apply 0).continuousAt.eventually (Icc_mem_nhds hI.1 hI.2)))
  have hs : D ⊆ slab (Icc a b) := fun _ hx => (hD hx).2
  have hw : EqOn w id D := fun _ hx => (hD hx).1
  refine ⟨D, ho, hp, Ioo a b, isOpen_Ioo, hI, u,
    (Vary.continuous hab (by omega) hA hf hu).mono (Set.prod_mono Ioo_subset_Icc_self hs), ?_⟩
  intro t ht
  obtain ⟨h, e⟩ := hu t (Ioo_subset_Icc_self ht)
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · -- Interior regularity.
    refine ((h.hNear hab (by omega) ?_ ?_ ?_).hAt (mem_of_superset (ho.mem_nhds hx) hs)).cAt (by omega)
    · exact COn.hNear fun y hy => ((ac y hy).lower (Nat.cast_le.mpr (Nat.sub_le ..))).fst
    · exact COn.hNear fun y hy => ((ac y hy).lower (Nat.cast_le.mpr (Nat.sub_le ..))).snd
    · exact COn.hNear fun _ _ => contDiffAt_const
  · rw [h.eqn x (hs hx), Pi.zero_apply, add_zero, Function.comp_apply, hw hx]
    rfl
  · rintro x hx rfl
    constructor
    · simpa [f, ydata, slice, hw hx] using congrFun (congrArg Prod.fst e) x.tail
    · simpa [f, ydata, slice, hw hx] using congrFun (congrArg Prod.snd e) x.tail

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
