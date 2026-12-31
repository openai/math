module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Signal
import Mathlib.Analysis.PSeries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.MessageCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Regularity of schedules [V] F2

Regularity and vanishing jets on the axis,
including the center. The criterion there is that word exponent
`m + gain` be strictly higher than the number of derivatives.
Application to the law on messages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Price

open Radio -- internal

open Set Filter Topology Cyl Wedge

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem Cue.eventually {p : P} {φ : P → Schedule} {k : ℕ}
    (h : Cue k φ p) : ∀ᶠ q in 𝓝 p, Cue k φ q := /-impl-/ by
  obtain ⟨B, hB, h₀⟩ := h.tight
  refine eventually_of_follows fun q hq => ?_
  have he : Ev (∀ n x, CAt k (fun z : P × X 3 => φ z.1 n z.2) (q, x)) :=
    Ev.forall_iff.mpr fun n => Ev.forall_iff.mpr fun x => cue_regular h hq n x
  evt [he, hq.ev h₀.eventually_nhds] with hr hs
  exact ⟨h.finite, ⟨B, hB, hs⟩, hr⟩

section
open scoped Dominance

variable {c : Config} {w : Word}
  {p : P} {φ : P → Schedule} {v : P → Rates} {L t : P → ℝ} {x : P → X 3}

/-- A fixed inactive index contributes nothing on a neighborhood. -/
theorem pulse_inactive {B : Set (X 3)} (hg : Good c (v p))
    (hb : Tight B) (he : ∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B)
    (hv : CAt 0 v p) (hL : CAt 0 L p) (ht : CAt 0 t p) (hx : CAt 0 x p)
    {n : ℤ} (hn : n ∉ audience B (v p) (L p) (t p) (x p)) :
    (fun q => pulse c (v q) (φ q n) w (t q - n * L q) (x q)) =ᶠ[𝓝 p] fun _ => 0 := /-impl-/ by
  have hc := (locate_reg hg.pos.ne' hv (ht.sub (hL.const_smul (n : ℝ))) hx).continuousAt
  filter_upwards [he, hc.eventually (hb.compact.isClosed.isOpen_compl.mem_nhds hn)] with q h hq
  exact pulse_eq_zero (fun he => hq (h n he))

/-- Off center: locally finite sum, no exponent criterion. -/
theorem message_reg_off {k : ℕ∞}
    (hg : Good c (v p)) (hl : 0 < L p)
    (hw : x p ≠ focus)
    (hf : Cue (k + w.need c) φ p)
    (hv : CAt k v p) (hL : CAt k L p) (ht : CAt k t p) (hx : CAt k x p) :
    CAt k (fun q => message c (v q) (L q) (φ q) w (t q) (x q)) p := /-impl-/ by
  obtain ⟨B, hB, h⟩ := hf.tight
  have he := message_germ hg hl hw hB h hv.continuousAt hL.continuousAt ht.continuousAt
    hx.continuousAt
    (hB.audience_finite hg hl (t := t p) (x := x p)).coe_toFinset.symm.subset
  refine ContDiffAt.congr_of_eventuallyEq ?_ (he.mono fun _ e => e w)
  exact ContDiffAt.sum fun n _ =>
    pulse_reg hg.pos.ne' hv (ht.sub (hL.const_smul (n : ℝ))) hx (hf.reg n _)

variable [Axes P ι] [Fintype ι] {k : ℕ}
  (hg : Good c (v p)) (hl : 0 < L p)
  (hw : x p = focus → (k : ℝ) < m (v p) + w.gain (v p))
  (hf : Cue (k + (w.need c : ℕ∞)) φ p)
  (hv : CAt k v p) (hL : CAt k L p) (ht : CAt k t p) (hx : CAt k x p)
include ι hg hl hw hf hv hL ht hx

/-- Sum through derivatives by inverse-square index domination.
For this it suffices to show ordinary symbol bounds (cost 1)
of that size at any point on the monad (`Radio.smooth_series`). -/
theorem series_reg :
    CAt k (fun q => message c (v q) (L q) (φ q) w (t q) (x q)) p ∧
    ∀ u : List ι, u.length ≤ k → HasSum
      (fun n : ℤ => pds u (fun q => pulse c (v q) (φ q n) w (t q - n * L q) (x q)) p)
      (pds u (fun q => message c (v q) (L q) (φ q) w (t q) (x q)) p) := /-impl-/ by
  have hb : Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    simpa [summable_int_iff_summable_nat_and_neg, one_div, add_comm] using h
  unfold message
  suffices hj : SumJet k (fun q n => pulse c (v q) (φ q n) w (t q - n * L q) (x q)) p by
    refine ⟨hj.reg, fun u hu => ?_⟩
    rw [hj.pds u (by simpa)]
    exact (hj.abs u (by simpa)).of_norm.hasSum
  refine smooth_series hb ?_
  intro q hq n
  obtain ⟨B, hB, hs⟩ := hf.tight
  have gv := CvJet.fixed hv hq
  have gl := CvJet.fixed hL hq
  have gt := CvJet.fixed ht hq
  have gx := CvJet.fixed hx hq
  have st := stage hB hg hl gv.val gl.val
  by_cases hn : Ev (n ∈ audience B (v q) (L q) (t q) (x q))
  case neg =>
    apply Gauge.Sym.zero.congr
    evt [st.good, hq.ev hs.eventually_nhds, Ev.not_iff.mpr hn, gv.uc 0 (by simp),
        gl.uc 0 (by simp), gt.uc 0 (by simp), gx.uc 0 (by simp)] with g hs hn hv hL ht hx
    exact pulse_inactive g hB hs hv hL ht hx hn
  let d : ℋ ℝ := depth (v q) (n * L q) (t q)
  have hd : Ev (d = depth (v q) (n * L q) (t q)) := Ev.all rfl
  have hp : Ev (0 < d) := Ev.all (Real.exp_pos _)
  have hb := st.level.depth_dom hn hd gx.val.dom
  -- Relative time inherits a drift proportional to index; absorbed by inverse depth.
  have ht' : ordinary.Drift k (fun p => t p - n * L p) q (fun _ => 1) d⁻¹ := by
    refine (gt.sym.drift.mono (by dominance only [hp, hb])).sub
      (((Gauge.Sym.const (a := (n : ℋ ℝ)) .refl).mul gl.sym).drift.mono ?_)
    dominance! only [index_loss st.level hd gt.val.dom hb 1 zero_lt_one, hp]
  refine (sym_pulse_simple (φ := fun p => φ p n) (x := x) (w := w)
    (t := fun p => t p - n * L p) (d := d) st.toCalibrated
    hd (st.limited_box _ hn) hb gv.sym.drift ht' gx.sym.drift (cue_sym hf hq n _)).mono ?_
  have hs := (Weight.m.add (Weight.gain w)).smooth _ hg.pos.ne'
  have hm := (gv.val.post hs.continuousAt).sub_const (k : ℝ)
  simpa only [one_mul] using depth_decay st.level hd hn gx.val gt.val.dom hm
    (fun e => sub_pos.mpr (hw e))

/-- Finite-order regularity including through the center. -/
theorem message_reg :
    CAt k (fun q => message c (v q) (L q) (φ q) w (t q) (x q)) p := /-impl-/
  (series_reg hg hl hw hf hv hL ht hx).1

/-- Include any finite superset of audience to compute jets. -/
theorem message_jet {B : Set (X 3)}
    (hb : Tight B) (he : ∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B)
    {S : Finset ℤ} (hS : audience B (v p) (L p) (t p) (x p) ⊆ (S : Set ℤ))
    (u : List ι) (hu : u.length ≤ k) :
    pds u (fun q => message c (v q) (L q) (φ q) w (t q) (x q)) p =
      ∑ n ∈ S, pds u (fun q => pulse c (v q) (φ q n) w (t q - n * L q) (x q)) p := /-impl-/ by
  refine ((series_reg hg hl hw hf hv hL ht hx).2 u hu).unique (hasSum_sum_of_ne_finset_zero ?_)
  intro n hn
  rw [pds_congr u (pulse_inactive hg hb he (hv.lower bot_le) (hL.lower bot_le)
    (ht.lower bot_le) (hx.lower bot_le) (fun ha => hn (hS ha)))]
  simp

theorem message_flat (he : X.tail (x p - focus) = 0)
    (u : List ι) (hu : u.length ≤ k) :
    pds u (fun q => message c (v q) (L q) (φ q) w (t q) (x q)) p = 0 := /-impl-/ by
  obtain ⟨B, hb, hs⟩ := hf.tight
  rw [message_jet hg hl hw hf hv hL ht hx hb hs (S := ∅) (by simp [audience_axis hb he]) u hu,
    Finset.sum_empty]

end

/-- Message-level law; sum the pulse laws over the audience.
For the words in question, the exponent is ample for two derivatives. -/
theorem total_law {c : Config} {v : Rates} {φ : Schedule} {L : ℝ}
    (hg : Good c v) (hl : 0 < L) (hf : Playlist c.W φ) (x : X 4) :
    Signal.Law c v (total c v L φ) x := /-impl-/ by
  obtain ⟨B, hb, hs⟩ := hf.active
  let H (n : ℤ) := single c v (φ n) (n * L)
  have E := hb.audience_finite hg hl (t := x 0) (x := X.tail x)
  let S := E.toFinset
  have ev (w) : total c v L φ w x = ∑ n ∈ S, H n w x :=
    message_sum (fun n hn ha => hn (E.coe_toFinset.symm.subset (hs n ha)))
  have hjet {w : Word} (hw : w.Small c) :
      CAt 2 (total c v L φ w) x ∧ ∀ i,
        pd i (total c v L φ w) x = ∑ n ∈ S, pd i (H n w) x := by
    have hk : X.tail x = focus → ((2 : ℕ) : ℝ) < m v + w.gain v := by
      intro _
      have h := hg.reg
      unfold Config.W at h
      price only [h, hg.m_bounds, w.gain_lower hg, hw.2, d_pos hg]
    have hf' := (hf.cue x).lower (need_small hg hw)
    have hv : CAt 2 (fun _ => v) x := contDiffAt_const
    have hL : CAt 2 (fun _ => L) x := contDiffAt_const
    have ht : CAt 2 (fun x => x 0) x := contDiffAt_apply ..
    have hx : CAt 2 X.tail x := X.contDiff_tail.contDiffAt
    exact ⟨message_reg (v := fun _ => v) hg hl hk hf' hv hL ht hx,
      fun i => message_jet (v := fun _ => v) hg hl hk hf' hv hL ht hx hb (.of_forall fun _ => hs)
        E.coe_toFinset.symm.subset [i] (by simp)⟩
  -- Apply the single laws and sum, now just a linear calculation.
  have hlaw (n) : Signal.Law c v (H n) x :=
    single_law hg (fun y _ => hf.reg n y) _ _
  refine ⟨fun hw => (hjet hw).1, ?_, ?_, ?_, ?_⟩
  · intro i w hw
    rw [ev, ev, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ => (hlaw n).mul i hw
  · intro i w hw
    rw [(hjet (small_tail hw)).2, ev]
    exact Finset.sum_congr rfl fun n _ => (hlaw n).diff i hw
  · intro w hw
    rw [(hjet hw).2, ev]
    exact Finset.sum_congr rfl fun n _ => (hlaw n).prim hw
  · intro w hw
    have hgen : gen v (w.gain v) (∑ n ∈ S, H n w x) = ∑ n ∈ S, gen v (w.gain v) (H n w x) := by
      unfold gen
      rw [show turn (∑ n ∈ S, H n w x) = ∑ n ∈ S, turn (H n w x) from map_sum spinL _ _]
      simp only [Finset.smul_sum, Finset.sum_add_distrib]
    rw [ev, hgen]
    unfold carry
    simp only [(hjet hw).2, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => (hlaw n).transport hw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
